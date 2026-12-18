import PEPSProofs.GaugeGroupingNetworkInsertions
import PEPSProofs.GaugeGroupingRecorded

/-! Keeping some of the gauge labels in the actual PEPS contraction. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {V X : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [Fintype X] [DecidableEq X]

/-- The bonds in `S` are resolved in the gauge specified by `G`. -/
def selectedGaugeProjectors (G : Edge Γ → (Matrix X X ℂ)ˣ) (S : Finset (Edge Γ))
    (j : (e : S) → X) (e : Edge Γ) : Matrix X X ℂ :=
  if h : e ∈ S then gaugeCoordinateProjection (G e) (j ⟨e, h⟩) else 1

/-- The resolved actual contraction, with one label per selected bond. -/
def nativeGaugeAmplitude {P : V → Type*} (G : Edge Γ → (Matrix X X ℂ)ˣ) (S : Finset (Edge Γ))
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (j : (e : S) → X) (σ : (v : V) → P v) : ℂ :=
  graphInsertedBondNetwork (selectedGaugeProjectors G S j) A σ

private abbrev unselected (T S : Finset (Edge Γ)) : Finset (Edge Γ) := SDiff.sdiff T S

private def splitRecordLabels {S T : Finset (Edge Γ)} (h : S ⊆ T) :
    ((e : T) → X) ≃ ((e : S) → X) × ((e : unselected T S) → X) where
  toFun j := (fun e ↦ j ⟨e.val, h e.property⟩,
    fun e ↦ j ⟨e.val, (Finset.mem_sdiff.mp e.property).1⟩)
  invFun j e := if he : e.val ∈ S then j.1 ⟨e.val, he⟩
    else j.2 ⟨e.val, Finset.mem_sdiff.mpr ⟨e.property, he⟩⟩
  left_inv j := by funext e; dsimp only; split <;> rfl
  right_inv j := by
    apply Prod.ext
    · funext e
      simp [e.property]
    · funext e
      simp [(Finset.mem_sdiff.mp e.property).2]

omit [DecidableEq X] in
private theorem sum_graphInsertedBondNetwork_selected {P : V → Type*} (U : Finset (Edge Γ))
    (K : Edge Γ → Matrix X X ℂ) (M : (e : U) → X → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) (σ : (v : V) → P v) :
    (∑ j : (e : U) → X, graphInsertedBondNetwork
      (fun e ↦ if he : e ∈ U then M ⟨e, he⟩ (j ⟨e, he⟩) else K e) A σ) =
        graphInsertedBondNetwork (fun e ↦ if he : e ∈ U then ∑ k, M ⟨e, he⟩ k else K e) A σ := by
  classical
  unfold graphInsertedBondNetwork
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  let F (e : Edge Γ) (m : Matrix X X ℂ) := m (q e).1 (q e).2
  change (∑ j : (e : U) → X, ∏ e, F e (if he : e ∈ U then M ⟨e, he⟩ (j ⟨e, he⟩) else K e)) =
    ∏ e, F e (if he : e ∈ U then ∑ k, M ⟨e, he⟩ k else K e)
  let V := SDiff.sdiff Finset.univ U
  have hprod (j : (e : U) → X) :
      (∏ e, F e (if he : e ∈ U then M ⟨e, he⟩ (j ⟨e, he⟩) else K e)) =
        (∏ e : U, F e.val (M e (j e))) * ∏ e ∈ V, F e (K e) := by
    let f (e : Edge Γ) := F e (if he : e ∈ U then M ⟨e, he⟩ (j ⟨e, he⟩) else K e)
    change (∏ e, f e) = _
    rw [← Finset.prod_sdiff (f := f) (Finset.subset_univ U), mul_comm,
      ← Finset.prod_coe_sort U f]
    apply congrArg₂ (· * ·)
    · exact Finset.prod_congr rfl fun e _ ↦ by simp [f, e.property]
    · apply Finset.prod_congr rfl
      intro e he
      simp [f, (Finset.mem_sdiff.mp he).2]
  have hprodSum :
      (∏ e, F e (if he : e ∈ U then ∑ k, M ⟨e, he⟩ k else K e)) =
        (∏ e : U, ∑ k, F e.val (M e k)) * ∏ e ∈ V, F e (K e) := by
    let f (e : Edge Γ) := F e (if he : e ∈ U then ∑ k, M ⟨e, he⟩ k else K e)
    change (∏ e, f e) = _
    rw [← Finset.prod_sdiff (f := f) (Finset.subset_univ U), mul_comm,
      ← Finset.prod_coe_sort U f]
    apply congrArg₂ (· * ·)
    · exact Finset.prod_congr rfl fun e _ ↦ by simp [f, F, e.property, Matrix.sum_apply]
    · apply Finset.prod_congr rfl
      intro e he
      simp [f, (Finset.mem_sdiff.mp he).2]
  simp_rw [hprod, hprodSum]
  rw [← Finset.sum_mul]
  exact congrArg (fun c : ℂ ↦ c * ∏ e ∈ V, F e (K e))
    (Fintype.prod_sum (fun e k ↦ F e.val (M e k))).symm

/-- Coherently summing all labels in `T \ S` leaves just the chosen gauge labels on `S`. -/
theorem nativeGaugeAmplitude_sum_fiber {P : V → Type*}
    (G : Edge Γ → (Matrix X X ℂ)ˣ) {S T : Finset (Edge Γ)} (h : S ⊆ T)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (s : (e : S) → X) (σ : (v : V) → P v) :
    (∑ j : (e : T) → X, if (splitRecordLabels h j).1 = s then nativeGaugeAmplitude G T A j σ else 0) =
      nativeGaugeAmplitude G S A s σ := by
  classical
  rw [← (splitRecordLabels h).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single s]
  · simp only [ite_true, nativeGaugeAmplitude]
    have he (j : (e : unselected T S) → X) :
        selectedGaugeProjectors G T ((splitRecordLabels h).symm (s, j)) =
          (fun e ↦ if he : e ∈ SDiff.sdiff T S then gaugeCoordinateProjection (G e) (j ⟨e, he⟩)
            else selectedGaugeProjectors G S s e) := by
      funext e
      by_cases hs : e ∈ S
      · simp [selectedGaugeProjectors, splitRecordLabels, hs, h hs]
      · by_cases ht : e ∈ T
        · simp [selectedGaugeProjectors, splitRecordLabels, hs, ht]
        · simp [selectedGaugeProjectors, hs, ht]
    simp_rw [he]
    rw [sum_graphInsertedBondNetwork_selected (unselected T S) (selectedGaugeProjectors G S s)
      (fun e k ↦ gaugeCoordinateProjection (G e.val) k) A σ]
    congr 1
    funext e
    by_cases he : e ∈ SDiff.sdiff T S
    · simp [he, sum_gaugeCoordinateProjection, selectedGaugeProjectors, (Finset.mem_sdiff.mp he).2]
    · simp [he]
  · intro j _ hj
    simp [hj]
  · simp

/-- The norm after keeping a subset of the actual crossing records is bounded by
the absolute real sum of the original grouped ket–bra weights. -/
theorem nativeGaugeNormSq_le_absoluteSum {P : V → Type*} [∀ v, Fintype (P v)]
    (G : Edge Γ → (Matrix X X ℂ)ˣ) {S T : Finset (Edge Γ)} (h : S ⊆ T)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) :
    (∑ s : (e : S) → X, ∑ σ : (v : V) → P v, ‖nativeGaugeAmplitude G S A s σ‖ ^ 2) ≤
      ∑ j : (e : T) → X, ∑ k : (e : T) → X,
        |(groupedWeight (nativeGaugeAmplitude G T A) j k).re| := by
  classical
  have hc := recordedNormSq_le_sum_abs_re (nativeGaugeAmplitude G T A)
    (fun j ↦ (splitRecordLabels h j).1)
  rw [recordedNormSq] at hc
  simp_rw [nativeGaugeAmplitude_sum_fiber G h A] at hc
  rw [Finset.sum_comm]
  exact hc

end PEPSProofs.GaugeGrouping
