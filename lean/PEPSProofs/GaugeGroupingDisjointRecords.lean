import PEPSProofs.GaugeGroupingOpenNetwork

/-! Apply local Gram domination on disjoint site sets of the native graph. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace PEPSProofs.GaugeGrouping

variable {V X J : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [Fintype X] [DecidableEq X] [Fintype J]

private def replaceInternal (R : Finset V) (K U : Edge Γ → Matrix X X ℂ) :
    Edge Γ → Matrix X X ℂ :=
  fun e ↦ if e.1.1 ∈ R ∧ e.1.2 ∈ R then U e else K e

/-- Install the chosen insertions region by region, leaving all other bonds alone. -/
def installRegionRecords : {n : ℕ} → (Fin n → Finset V) →
    (Edge Γ → Matrix X X ℂ) → (Fin n → J → Edge Γ → Matrix X X ℂ) →
    (Fin n → J) → Edge Γ → Matrix X X ℂ
  | 0, _, K, _, _ => K
  | _ + 1, R, K, U, j =>
    replaceInternal (R 0) (installRegionRecords (Fin.tail R) K (Fin.tail U) (Fin.tail j)) (U 0 (j 0))

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] [Fintype J] in
private theorem installRegionRecords_untouched {n : ℕ} (R : Fin n → Finset V)
    (K : Edge Γ → Matrix X X ℂ) (U : Fin n → J → Edge Γ → Matrix X X ℂ)
    (j : Fin n → J) (e : Edge Γ)
    (h : ∀ i, ¬ (e.1.1 ∈ R i ∧ e.1.2 ∈ R i)) :
    installRegionRecords R K U j e = K e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [installRegionRecords, replaceInternal, ite_eq_right (h 0)]
    exact ih (Fin.tail R) (Fin.tail U) (Fin.tail j) (fun i ↦ h i.succ)

omit [DecidableEq X] in
private theorem regionalPhysicalMatrix_congr_internal {P : V → Type*} (R : Finset V)
    {K K' : Edge Γ → Matrix X X ℂ}
    (hK : ∀ e, e.1.1 ∈ R → e.1.2 ∈ R → K e = K' e)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) :
    regionalPhysicalMatrix R K A = regionalPhysicalMatrix R K' A := by
  have h : (fun e : {e : Edge Γ // e.1.1 ∈ R ∧ e.1.2 ∈ R} ↦ K e.val) =
      (fun e : {e : Edge Γ // e.1.1 ∈ R ∧ e.1.2 ∈ R} ↦ K' e.val) :=
    funext fun e ↦ hK e.val e.property.1 e.property.2
  ext x y
  exact congrArg (fun M ↦ graphOpenInsertedRegion R M A y x) h

/-- Disjoint regions each contribute the factor two from their local Gram comparison.
Previously installed records may occur anywhere in the exterior of the next region. -/
theorem graphNormSq_mul_pow_le_disjoint_records {P : V → Type*} [∀ v, Fintype (P v)]
    {n : ℕ} (R : Fin n → Finset V) (hdis : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (U : Fin n → J → Edge Γ → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (hgram : ∀ i, (2 : ℂ) • ((regionalPhysicalMatrix (R i) (fun _ ↦ 1) A)ᴴ *
        regionalPhysicalMatrix (R i) (fun _ ↦ 1) A) ≤
      ∑ j, (regionalPhysicalMatrix (R i) (U i j) A)ᴴ * regionalPhysicalMatrix (R i) (U i j) A) :
    (2 : ℝ) ^ n * (∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork (fun _ ↦ 1) A σ‖ ^ 2) ≤
      ∑ j : Fin n → J, ∑ σ : (v : V) → P v,
        ‖graphInsertedBondNetwork (installRegionRecords R (fun _ ↦ 1) U j) A σ‖ ^ 2 := by
  classical
  induction n with
  | zero => simp [installRegionRecords]
  | succ n ih =>
    let K (label : Fin n → J) :=
      installRegionRecords (Fin.tail R) (fun _ ↦ 1) (Fin.tail U) label
    let M (label : Fin n → J) (j : J) := replaceInternal (R 0) (K label) (U 0 j)
    have h_untouched (label : Fin n → J) (e : Edge Γ)
        (hR : e.1.1 ∈ R 0 ∨ e.1.2 ∈ R 0) : K label e = 1 := by
      apply installRegionRecords_untouched
      intro i hi
      have h := Finset.disjoint_left.mp (hdis (Fin.succ_ne_zero i).symm)
      rcases hR with hl | hr
      · exact h hl hi.1
      · exact h hr hi.2
    have hstep (label : Fin n → J) :
        2 * (∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork (K label) A σ‖ ^ 2) ≤
          ∑ j, ∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork (M label j) A σ‖ ^ 2 := by
      apply graphInsertedBondNetwork_normSq_le_sum_of_region_gram (R 0) (K label) (M label)
      · intro e
        exact h_untouched label e.val (e.property.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2))
      · intro j e
        rcases e.property with hl | hr
        · simp [M, replaceInternal, hl.2, h_untouched label e.val (Or.inl hl.1)]
        · simp [M, replaceInternal, hr.1, h_untouched label e.val (Or.inr hr.2)]
      · intro j e
        have hn : e.val.1.1 ∉ R 0 := (Finset.mem_sdiff.mp e.property.1).2
        simp [M, replaceInternal, hn]
      · have hC : regionalPhysicalMatrix (R 0) (K label) A =
            regionalPhysicalMatrix (R 0) (fun _ ↦ 1) A :=
          regionalPhysicalMatrix_congr_internal _ (fun e hl _ ↦ h_untouched label e (Or.inl hl)) A
        have hR (j : J) : regionalPhysicalMatrix (R 0) (M label j) A =
            regionalPhysicalMatrix (R 0) (U 0 j) A :=
          regionalPhysicalMatrix_congr_internal _ (fun e hl hr ↦ by simp [M, replaceInternal, hl, hr]) A
        simpa only [hC, hR] using hgram 0
    have htail := ih (Fin.tail R)
      (fun i j hij ↦ hdis (fun h ↦ hij (Fin.succ_injective _ h)))
      (Fin.tail U) (fun i ↦ hgram i.succ)
    calc
      _ ≤ 2 * ∑ label : Fin n → J, ∑ σ : (v : V) → P v,
          ‖graphInsertedBondNetwork (K label) A σ‖ ^ 2 := by
        rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_assoc]
        exact mul_le_mul_of_nonneg_left htail (by norm_num)
      _ ≤ ∑ label : Fin n → J, ∑ j, ∑ σ : (v : V) → P v,
          ‖graphInsertedBondNetwork (M label j) A σ‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun label _ ↦ hstep label
      _ = _ := by
        rw [Finset.sum_comm, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ J)).sum_comp,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun label _ ↦ ?_
        simp [M, K, installRegionRecords]

end PEPSProofs.GaugeGrouping
