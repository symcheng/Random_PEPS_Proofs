import PEPSProofs.ReadoutContourCountFiniteDLongPrefixPerimeterEighteen

/-! A contour estimate at 46/125 for the checkerboard packing argument.
Use the checked perimeter-18 prefix, the 18-turn closure cap for the
next eleven terms, and the seeded order-sixteen estimate thereafter. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open TenReturnData in
private theorem intermediate_count (k : ℕ) (hk : 8 ≤ k) :
    (elementaryPolygonCount k : ℝ) ≤
      2 * 738690 * (3 : ℝ) ^ (2 * k + 3 - 18) / (2 * (k : ℝ) + 4) := by
  let A := data.toAutomaton data_checked
  have hCard : 2 * (2 * (k : ℝ) + 4) * (elementaryPolygonCount k : ℝ) ≤
      (4 * 738690) * (A.accepted A.start (2 * k + 3 - 18)).card := by
    exact_mod_cast A.directedPolygonCount_le_accepted_card_with_simple_completion k 18 738690
      (by decide) (by omega) eighteenSimpleTurnCompletionCard_le
  have hCount := A.accepted_card_le _ data.rate_nonnegative
    (data.weight_ge_one_of_check data_checked) (data.row_le_of_check data_checked)
    (2 * k + 3 - 18) A.start
  change ((A.accepted A.start (2 * k + 3 - 18)).card : ℝ) ≤
    ((1 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) / (1 : ℕ)) ^ (2 * k + 3 - 18) at hCount
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one, one_mul] at hCount
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hCard, hCount]

set_option maxHeartbeats 1200000 in
private theorem checkerboard_polygon_prefix :
    (∑ k ∈ Finset.range 19, (elementaryPolygonCount k : ℝ) *
      (46 / 125 : ℝ) ^ (2 * k + 4)) ≤ 3886 / 100000 := by
  let z : ℝ := 46 / 125
  rw [show 19 = 8 + 11 by rfl, Finset.sum_range_add, polygonPrefix_through_eighteen]
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum (g := fun i ↦
    (2 * 738690 * (3 : ℝ) ^ (2 * (8 + i) + 3 - 18) / (2 * ((8 + i : ℕ) : ℝ) + 4)) *
      z ^ (2 * (8 + i) + 4)) fun i _ ↦
        mul_le_mul_of_nonneg_right (intermediate_count (8 + i) (by omega)) (by positivity))) ?_
  norm_num [z, Finset.sum_range_succ]

set_option maxHeartbeats 8000000 in
/-- The seed has length 22 and closing words have length 18, so the
seeded estimate applies from 2k+3 ≥ 40, i.e. k = 19. -/
theorem checkerboard_polygon_tight :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (46 / 125 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (46 / 125) ≤ 469 / 10000 := by
  have hz : (0 : ℝ) ≤ 46 / 125 := by norm_num
  have hr : ((67347 : ℕ) : ℝ) / (25000 : ℕ) * (46 / 125) < 1 := by norm_num
  obtain ⟨hs, h⟩ := OrderSixteenRate.baseData.polygonSeries_prefix_tail_of_simple_completion_seed_check
    OrderSixteenRate.orderSixteen_checkedSeed (by decide : 0 < (18 : ℕ))
    eighteenSimpleTurnCompletionCard_le hz hr 19 32 (by decide)
  have hw : OrderSixteenRate.seedWeight (OrderSixteenRate.project OrderSixteenRate.baseData.start) =
      4948489737 := by decide +kernel
  refine ⟨hs, h.trans ((add_le_add_left checkerboard_polygon_prefix _).trans ?_)⟩
  norm_num [hw, Finset.sum_range_succ]

/-- Weaker constant used by the monotone large-D estimate. -/
theorem checkerboard_polygon_series :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (46 / 125 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (46 / 125) ≤ 99 / 2000 := by
  exact ⟨checkerboard_polygon_tight.1, checkerboard_polygon_tight.2.trans (by norm_num)⟩

end PEPSProofs.ReadoutBorn
