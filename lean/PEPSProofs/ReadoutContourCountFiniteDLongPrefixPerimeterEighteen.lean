import PEPSProofs.ReadoutContourCountFiniteDLongPrefixPerimeterFourteenSixteen
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixBranches
import PEPSProofs.ReadoutContourCountFiniteDLongSmallPrefix
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixCutoff

/-! Extend the exact finite prefix to perimeter eighteen and state the
remaining weighted inequality in terms of the larger coefficients. -/

set_option warningAsError true

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

section

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem count_eighteen_00 : bitsetPolygonTwoTurnCount 7 0 0 = 0 := by decide +kernel
private theorem count_eighteen_01 : bitsetPolygonTwoTurnCount 7 0 1 = 2291 := by decide +kernel
private theorem count_eighteen_02 : bitsetPolygonTwoTurnCount 7 0 2 = 3625 := by decide +kernel
private theorem count_eighteen_10 : bitsetPolygonTwoTurnCount 7 1 0 = 2293 := by decide +kernel
private theorem count_eighteen_11 : bitsetPolygonTwoTurnCount 7 1 1 = 3524 := by decide +kernel
private theorem count_eighteen_12 : bitsetPolygonTwoTurnCount 7 1 2 = 1707 := by decide +kernel
private theorem count_eighteen_20 : bitsetPolygonTwoTurnCount 7 2 0 = 1447 := by decide +kernel
private theorem count_eighteen_21 : bitsetPolygonTwoTurnCount 7 2 1 = 381 := by decide +kernel
private theorem count_eighteen_22 : bitsetPolygonTwoTurnCount 7 2 2 = 0 := by decide +kernel

end

theorem elementaryPolygonCount_seven : elementaryPolygonCount 7 = 15268 := by
  rw [elementaryPolygonCount_eq_two_turns]
  simp only [show List.finRange 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, count_eighteen_00, count_eighteen_01, count_eighteen_02,
    count_eighteen_10, count_eighteen_11, count_eighteen_12, count_eighteen_20,
    count_eighteen_21, count_eighteen_22]
  rfl

theorem polygonPrefix_through_eighteen (z : ℝ) :
    (∑ k ∈ Finset.range 8, (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) =
      z ^ 4 + 2 * z ^ 6 + 7 * z ^ 8 + 28 * z ^ 10 + 124 * z ^ 12 +
        588 * z ^ 14 + 2938 * z ^ 16 + 15268 * z ^ 18 := by
  norm_num [Finset.sum_range_succ, elementaryPolygonCount_zero, elementaryPolygonCount_one,
    elementaryPolygonCount_two, elementaryPolygonCount_three, elementaryPolygonCount_four,
    elementaryPolygonCount_five, elementaryPolygonCount_six, elementaryPolygonCount_seven]

private theorem polygonPrefix_eighteen_bound :
    (∑ k ∈ Finset.range 8, (elementaryPolygonCount k : ℝ) *
      (739 / 2000 : ℝ) ^ (2 * k + 4)) ≤ 29421 / 1000000 := by
  rw [polygonPrefix_through_eighteen]
  norm_num

/-- A bound for perimeters twenty through one hundred and ten
completes the original weighted prefix certificate. -/
theorem manuscript_readoutPrefix_le_of_after_eighteen
    (hRemaining : (∑ k ∈ Finset.range 46, (elementaryPolygonCount (8 + k) : ℝ) *
      (739 / 2000 : ℝ) ^ (2 * (8 + k) + 4)) ≤ 1109 / 1000000) :
    (∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) *
      (739 / 2000 : ℝ) ^ (2 * k + 4)) ≤ 3053 / 100000 := by
  rw [show (54 : ℕ) = 8 + 46 from rfl, Finset.sum_range_add]
  linarith only [polygonPrefix_eighteen_bound, hRemaining]

/-- Using the sharper infinite tail, the remaining finite certificate
starts at perimeter twenty and stops at perimeter one hundred and four. -/
theorem polygonSeries_le_of_after_eighteen_through_104
    (hRemaining : (∑ k ∈ Finset.range 43, (elementaryPolygonCount (8 + k) : ℝ) *
      (739 / 2000 : ℝ) ^ (2 * (8 + k) + 4)) ≤ 909 / 1000000) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 := by
  apply polygonSeries_le_of_orderSixteen_prefix_through_104
  rw [show (51 : ℕ) = 8 + 43 from rfl, Finset.sum_range_add]
  linarith only [polygonPrefix_eighteen_bound, hRemaining]

end PEPSProofs.ReadoutBorn
