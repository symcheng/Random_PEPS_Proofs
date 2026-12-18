import PEPSProofs.CheckerboardStarPlanarCheckedRow
import PEPSProofs.CheckerboardWhiteGenerationCertificate

/-! A detached white root removes its own weight from the frontier.
The white-generation detached tariff then pays the distance discount. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open FrontierFive (Cut)
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At a root without fresh neighbors, each other selected endpoint
keeps its original weight after the matrix deletion. -/
theorem cutWeightPrices_detached_product (c : Cut G) (black : V → Bool) (x : V)
    (hx : x ∈ c.selected.image Prod.fst) (hFresh : c.freshNeighbors x = ∅)
    (hJ : (∅ : Finset V) ⊆ c.freshNeighbors x) :
    (cutWeightPrices (c.eraseRoot x ∅ hJ true) black).prod *
      weight (black x) (c.profile x).1 (c.profile x).2 = (cutWeightPrices c black).prod := by
  let prior := (c.selected.image Prod.fst).erase x
  have hRemote (y : V) (hy : y ∈ prior) : ¬ G.Adj y x := by
    obtain ⟨⟨v, z⟩, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
    intro hv
    have hf : v ∈ c.freshNeighbors x := Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset x v).mpr hv.symm, (c.valid (v, z) he).2.1⟩
    simp only [hFresh, Finset.notMem_empty] at hf
  have hNear : prior.filter (fun y ↦ G.Adj y x) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y hy ↦ hRemote y hy
  have hFar : prior.filter (fun y ↦ ¬ G.Adj y x) = prior :=
    Finset.filter_true_of_mem hRemote
  have hSplit := cutWeightPrices_matrix_eq c black x ∅ hJ
  change _ = ((prior.filter fun y ↦ G.Adj y x) ∪ ∅).val.map _ +
    (prior.filter fun y ↦ ¬G.Adj y x).val.map _ at hSplit
  simp only [hNear, hFar, Finset.union_empty, Finset.empty_val, Multiset.map_zero, zero_add] at hSplit
  rw [hSplit]
  change (∏ y ∈ prior, weight (black y) (c.profile y).1 (c.profile y).2) *
      weight (black x) (c.profile x).1 (c.profile x).2 =
    ∏ y ∈ c.selected.image Prod.fst, weight (black y) (c.profile y).1 (c.profile y).2
  exact Finset.prod_erase_mul _ _ hx

private theorem whiteDetached_tariffs (o t : Fin 5) (ho : 0 < o.val) (h : o.val + t.val = 4) :
    detached false o.val t.val = CheckerboardWhiteGeneration.beta false o.val t.val *
        (1 - 1 / (2 * (6 : ℚ) ^ 4)) ∧
      0 ≤ detached false o.val t.val ∧
      CheckerboardWhiteGeneration.endpointWeight false o.val t.val = weight false o.val t.val := by
  decide +kernel +revert

/-- An actual detached deletion on an all-white frontier preserves the
general stopping bound, given the smaller-depth bound for its child. -/
theorem whiteDetachedDiscountedDeletionCharge_le (c : Cut G) (black : V → Bool) (x : V)
    (hWhite : c.blackSelected black = ∅) (hx : x ∈ c.selected.image Prod.fst)
    (hDegree : G.degree x = 4) (hFresh : c.freshNeighbors x = ∅)
    (matrix scalar : Inputs c x → ℝ)
    (hMatrix : ∀ J : Inputs c x, matrix J ≤
      (generalStopPrice (c.eraseRoot x J.val (Finset.mem_powerset.mp J.property) true) black : ℝ)) :
    discountedDeletionCharge c black x .detached matrix scalar ≤ (generalStopPrice c black : ℝ) := by
  let J₀ : Inputs c x := ⟨∅, Finset.empty_mem_powerset _⟩
  let hJ : (∅ : Finset V) ⊆ c.freshNeighbors x := Finset.empty_subset _
  let d := c.eraseRoot x ∅ hJ true
  obtain ⟨⟨y, z⟩, hz, rfl⟩ := Finset.mem_image.mp hx
  have hBlack : black y = false := by
    cases h : black y
    · rfl
    · have hBad : (y, z) ∈ c.blackSelected black := Cut.mem_blackSelected.mpr ⟨hz, h⟩
      simp [hWhite] at hBad
  have hSelected : 0 < (c.profile y).1 :=
    Finset.card_pos.mpr ⟨z, Cut.mem_selectedAt.mpr hz⟩
  have hProfile := c.profile_fresh_sum y
  rw [hFresh, Finset.card_empty, hDegree, add_zero] at hProfile
  obtain ⟨hRateEq, hRate₀, hWeightEq⟩ :=
    whiteDetached_tariffs ⟨(c.profile y).1, by omega⟩ ⟨(c.profile y).2, by omega⟩ hSelected hProfile
  change detached false (c.profile y).1 (c.profile y).2 = _ at hRateEq
  change 0 ≤ detached false (c.profile y).1 (c.profile y).2 at hRate₀
  have hRate := CheckerboardWhiteGeneration.white_detached_rate_lt hSelected hProfile
  rw [← hRateEq, hWeightEq] at hRate
  have hChildWhite : d.blackSelected black = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    obtain ⟨he, hColor⟩ := Cut.mem_blackSelected.mp he
    have hOld : e ∈ c.selected := by
      have hFilter : e ∈ c.selected.filter (fun a ↦ a.1 ≠ y) := by
        simpa only [d, Cut.eraseRoot, ite_true, Finset.image_empty, Finset.union_empty] using he
      exact (Finset.mem_filter.mp hFilter).1
    have hBad : e ∈ c.blackSelected black := Cut.mem_blackSelected.mpr ⟨hOld, hColor⟩
    simp [hWhite] at hBad
  let W : ℝ := (cutWeightPrices d black).prod
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact_mod_cast Multiset.prod_nonneg (cutWeightPrices_nonneg d black)
  have hFactor : mixedFactor 0 = 1 := by decide +kernel
  have hBound : matrix J₀ ≤ W := by
    have h := hMatrix J₀
    change matrix J₀ ≤ (generalStopPrice d black : ℝ) at h
    refine h.trans ?_
    by_cases hEmpty : d.selected = ∅
    · simpa only [generalStopPrice, ite_eq_left hEmpty, Rat.cast_zero] using hW
    · simp only [generalStopPrice, ite_eq_right hEmpty, hChildWhite, Finset.card_empty,
        hFactor, one_mul, W, le_refl]
  have hParent : (generalStopPrice c black : ℝ) =
      W * (weight false (c.profile y).1 (c.profile y).2 : ℝ) := by
    rw [generalStopPrice, ite_eq_right (Finset.ne_empty_of_mem hz), hWhite, Finset.card_empty,
      hFactor, one_mul, ← cutWeightPrices_detached_product c black y hx hFresh hJ, hBlack, Rat.cast_mul]
  have hRateReal : (detached false (c.profile y).1 (c.profile y).2 : ℝ) ≤
      (99999 / 100000 : ℝ) * (weight false (c.profile y).1 (c.profile y).2 : ℝ) := by
    have hCast := Rat.cast_mono (K := ℝ) hRate.le
    push_cast at hCast
    have hWeight : (0 : ℝ) ≤ (weight false (c.profile y).1 (c.profile y).2 : ℝ) := by
      unfold weight
      split <;> positivity
    linarith
  rw [discountedDeletionCharge, hBlack, hParent, div_le_iff₀ (by norm_num : (0 : ℝ) < 99999 / 100000)]
  change (detached false (c.profile y).1 (c.profile y).2 : ℝ) * matrix J₀ ≤ _
  calc
    _ ≤ (detached false (c.profile y).1 (c.profile y).2 : ℝ) * W :=
      mul_le_mul_of_nonneg_left hBound (by exact_mod_cast hRate₀)
    _ ≤ ((99999 / 100000 : ℝ) * (weight false (c.profile y).1 (c.profile y).2 : ℝ)) * W :=
      mul_le_mul_of_nonneg_right hRateReal hW
    _ = _ := by ring

end PEPSProofs.ReadoutBorn.CheckerboardStar
