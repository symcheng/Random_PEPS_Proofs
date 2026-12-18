import PEPSProofs.AmplitudeFinitePowersFilledPair

/-! Nonnegative character sums for a fixed exterior. The label swaps are commuting involutions. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}
variable {P S B I : Finset V} {v : V} {k : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem pinPerm_insert (hv : v ∉ A) (i : PinLabels G O D) :
    pinPerm O {v} (pinPerm O A i) = pinPerm O (insert v A) i ∧
    pinPerm O A (pinPerm O {v} i) = pinPerm O (insert v A) i ∧
    pinPerm O (insert v A) (pinPerm O {v} i) = pinPerm O A i := by
  refine ⟨?_, ?_, ?_⟩ <;> funext e <;>
    by_cases h : pinEnd e = v <;> simp [pinPerm_apply, flipAt, h, hv]

theorem overlap_insert (hv : v ∉ A) (f : PinLabels G O D → ℂ) {s : ℝ} (hs : |s| = 1) :
    let g := fun i ↦ f i + s * f (pinPerm O {v} i)
    (overlap g (pinPerm O A)).re = 2 *
      ((overlap f (pinPerm O A)).re + s * (overlap f (pinPerm O (insert v A))).re) := by
  intro g
  let b (i : PinLabels G O D) := f i * conj (f (pinPerm O A i)) +
    s * (f i * conj (f (pinPerm O (insert v A) i)))
  have he : overlap g (pinPerm O A) = (∑ i, b i) + ∑ i, b (pinPerm O {v} i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h₁, h₂, h₃⟩ := pinPerm_insert hv i
    simp only [b, g, h₁, h₂, h₃, map_add, map_mul, Complex.conj_ofReal]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl <;> push_cast <;> ring
  rw [he, Equiv.sum_comp (pinPerm O {v}) b]
  simp only [b, Finset.sum_add_distrib, ← Finset.mul_sum, overlap, Complex.add_re,
    Complex.re_ofReal_mul]
  ring

theorem pin_sign_nonneg (S : Finset V) (f : PinLabels G O D → ℂ)
    {χ : Finset V → ℝ} (hχ : SignCharacter χ) :
    0 ≤ ∑ A ∈ S.powerset, χ A * (overlap f (pinPerm O A)).re := by
  obtain ⟨a, ha, hχ⟩ := hχ
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he : pinPerm O ∅ (G := G) (D := D) = 1 := by
      ext i e <;> simp [pinPerm_apply, flipAt]
    simp only [Finset.powerset_empty, Finset.sum_singleton, hχ, Finset.prod_empty, one_mul,
      he, overlap, Equiv.Perm.one_apply, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  | @insert v S hv ih =>
    let g := fun i ↦ f i + a v * f (pinPerm O {v} i)
    refine nonneg_of_mul_nonneg_right (a := (2 : ℝ)) ?_ (by norm_num)
    refine (ih g).trans_eq ?_
    rw [Finset.sum_powerset_insert hv, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hvA := Finset.notMem_mono (Finset.mem_powerset.mp hA) hv
    rw [show (overlap g (pinPerm O A)).re = _ from overlap_insert hvA f (ha v),
      hχ, hχ, Finset.prod_insert hvA]
    ring

def freeEdges (G : SimpleGraph V) [DecidableRel G.Adj] (O : Finset V) :=
  Finset.univ.filter fun e : Edge G ↦ ¬edgeTouches O e

theorem freeEdges_product (O A : Finset V) (q : ℝ) :
    (∏ e ∈ freeEdges G O, spinBond q e A) = q ^ (pinCut G O A).card := by
  unfold spinBond
  rw [← Finset.prod_filter, Finset.prod_const, ← freeCut_card]
  congr 2
  ext e
  simp [freeEdges, freeCut, wickBoundaryEdges]
  tauto

def pinBase (X : SiteRows G D 1) (O A : Finset V) : ℝ :=
  (overlap (pinState X O) (pinPerm O A)).re / ((D : ℝ) ^ Fintype.card (Edge G)) ^ 2

theorem fieldWeight_eq [NeZero D] (X : SiteRows G D 1) (O A : Finset V) :
    fieldWeight X O A = (∏ e ∈ freeEdges G O, spinBond (D : ℝ)⁻¹ e A) * pinBase X O A := by
  rw [freeEdges_product, fieldWeight, normalizedReplicaContraction, field_overlap, pinBase]
  let q := (D : ℝ)⁻¹ ^ (pinCut G O A).card
  let r := ((D : ℝ) ^ Fintype.card (Edge G)) ^ 2
  have hq : (D : ℂ)⁻¹ ^ (pinCut G O A).card = (q : ℂ) := by simp [q]
  have hr : ((D : ℂ) ^ Fintype.card (Edge G)) ^ 2 = (r : ℂ) := by simp [r]
  rw [hq, hr, Complex.div_ofReal_re, Complex.re_ofReal_mul, mul_div_assoc]

theorem pin_bonds (X : SiteRows G D 1) (O S : Finset V) {q : ℝ} (hq : 0 ≤ q)
    (hu : q ≤ 1 / 2) (T : Finset (Edge G)) :
    let W := fun A ↦ (∏ e ∈ T, spinBond q e A) * pinBase X O A
    DominatedSigns S W W := by
  induction T using Finset.induction_on with
  | empty =>
    intro W χ hχ
    apply (abs_of_nonneg ?_).le
    simp only [W, Finset.prod_empty, one_mul, pinBase, ← mul_div_assoc, ← Finset.sum_div]
    exact div_nonneg (pin_sign_nonneg S (pinState X O) hχ) (sq_nonneg _)
  | @insert e T he ih =>
    have hχ : SignCharacter (bondSign e) := (spin_character _).mul (spin_character _)
    simp only [Finset.prod_insert he, mul_assoc, spinBond_eq] at ih ⊢
    apply ih.step hχ <;> exact (abs_of_nonneg (by linarith)).le

theorem pin_sign_edge [NeZero D] (X : SiteRows G D 1) (S : Finset V)
    (hu : (D : ℝ)⁻¹ ≤ 1 / 2) {e : Edge G} (he : e ∈ freeEdges G O) :
    DominatedSigns S (fun A ↦ (1 / 3 * bondSign e A) * fieldWeight X O A) (fieldWeight X O) := by
  let q := (D : ℝ)⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have hχ : SignCharacter (bondSign e) := (spin_character _).mul (spin_character _)
  let E := (freeEdges G O).erase e
  have hd := (pin_bonds X O S hq hu E).step hχ
    (a := (1 - q) / 6) (b := (1 + q) / 6) (c := (1 + q) / 2) (d := (1 - q) / 2)
    (by dsimp [q] at *; rw [abs_of_nonneg (by linarith)]; linarith)
    (by dsimp [q] at *; rw [abs_of_nonneg (by linarith)]; linarith)
  have hw : fieldWeight X O = fun A ↦ ((1 + q) / 2 + (1 - q) / 2 * bondSign e A) *
      ((∏ u ∈ E, spinBond q u A) * pinBase X O A) := by
    funext A
    rw [fieldWeight_eq, ← Finset.insert_erase he, Finset.prod_insert (Finset.notMem_erase _ _),
      spinBond_eq, mul_assoc]
  rw [hw]
  refine Eq.mp (congrArg (fun W ↦ DominatedSigns S W _) ?_) hd
  funext A
  by_cases hx : e.val.1 ∈ A <;> by_cases hy : e.val.2 ∈ A <;>
    simp only [bondSign, spinSign, hx, hy, ↓reduceIte] <;> ring

end PEPSProofs.AmplitudeFinitePowers
