import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

/-! Rational enclosures for the logarithms in the (D=6) window witness.
The argument is reduced to ([1,2]); mathlib provides the finite
arctanh series and a geometric remainder. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

def readoutEightLogUnitArgument (x : ℚ) : ℚ := (x - 1) / (x + 1)

def readoutEightLogUnitLower (x : ℚ) : ℚ :=
  2 * ∑ j ∈ Finset.range 16, readoutEightLogUnitArgument x ^ (2 * j + 1) / (2 * j + 1)

def readoutEightLogUnitUpper (x : ℚ) : ℚ :=
  readoutEightLogUnitLower x + 2 * readoutEightLogUnitArgument x ^ (2 * 16 + 1) /
    (1 - readoutEightLogUnitArgument x ^ 2)

theorem readoutEight_logUnit_enclosed (x : ℚ) (hx : 1 ≤ x) :
    (readoutEightLogUnitLower x : ℝ) ≤ Real.log x ∧
      Real.log x ≤ (readoutEightLogUnitUpper x : ℝ) := by
  have hxR : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  let y : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hDen : 0 < (x : ℝ) + 1 := by linarith
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hxR) hDen.le
  have hy1 : y < 1 := (div_lt_one hDen).2 (by linarith)
  have hRatio : (1 + y) / (1 - y) = x := by
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr hy1))).2
    dsimp [y]
    field_simp
    ring
  have hLower := Real.sum_range_le_log_div hy0 hy1 16
  have hUpper := Real.log_div_le_sum_range_add hy0 hy1 16
  rw [hRatio] at hLower hUpper
  have hPartial : (readoutEightLogUnitLower x : ℝ) =
      2 * ∑ j ∈ Finset.range 16, y ^ (2 * j + 1) / (2 * j + 1) := by
    simp [readoutEightLogUnitLower, readoutEightLogUnitArgument, y]
  have hRemainder : (readoutEightLogUnitUpper x : ℝ) =
      (readoutEightLogUnitLower x : ℝ) + 2 * y ^ (2 * 16 + 1) / (1 - y ^ 2) := by
    simp [readoutEightLogUnitUpper, readoutEightLogUnitArgument, y]
  rw [hRemainder, hPartial]
  constructor
  · linarith
  · rw [mul_div_assoc]
    linarith

/-- Multiply an interval by a signed scalar, reversing its endpoints when necessary. -/
def readoutEightScaleInterval (c : ℚ) (bounds : ℚ × ℚ) : ℚ × ℚ :=
  if c < 0 then (c * bounds.2, c * bounds.1)
  else (c * bounds.1, c * bounds.2)

theorem readoutEight_scaleInterval_enclosed {x : ℝ} (c : ℚ) (bounds : ℚ × ℚ)
    (hx : (bounds.1 : ℝ) ≤ x ∧ x ≤ (bounds.2 : ℝ)) :
    ((readoutEightScaleInterval c bounds).1 : ℝ) ≤ (c : ℝ) * x ∧
      (c : ℝ) * x ≤ ((readoutEightScaleInterval c bounds).2 : ℝ) := by
  unfold readoutEightScaleInterval
  split
  · rename_i hc
    have hc' : (c : ℝ) ≤ 0 := le_of_lt (by exact_mod_cast hc)
    simpa only [Rat.cast_mul] using
      ⟨mul_le_mul_of_nonpos_left hx.2 hc', mul_le_mul_of_nonpos_left hx.1 hc'⟩
  · rename_i hc
    have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast le_of_not_gt hc
    simpa only [Rat.cast_mul] using
      ⟨mul_le_mul_of_nonneg_left hx.1 hc', mul_le_mul_of_nonneg_left hx.2 hc'⟩

def readoutEightLogBounds (x : ℚ) (shift : ℤ) : ℚ × ℚ :=
  let r := x / (2 : ℚ) ^ shift
  let offset := readoutEightScaleInterval (shift : ℚ) (readoutEightLogUnitLower 2, readoutEightLogUnitUpper 2)
  (readoutEightLogUnitLower r + offset.1, readoutEightLogUnitUpper r + offset.2)

/-- The supplied binary shift only has to put the rational argument at
or above one. For the explicit witness it lies in ([1,2]) for accuracy. -/
theorem readoutEight_logBounds_enclosed (x : ℚ) (shift : ℤ)
    (hx : 1 ≤ x / (2 : ℚ) ^ shift) :
    ((readoutEightLogBounds x shift).1 : ℝ) ≤ Real.log x ∧
      Real.log x ≤ ((readoutEightLogBounds x shift).2 : ℝ) := by
  let r := x / (2 : ℚ) ^ shift
  have hEnclosure := readoutEight_logUnit_enclosed r hx
  have hBoundTwo := readoutEight_scaleInterval_enclosed (shift : ℚ)
    (readoutEightLogUnitLower 2, readoutEightLogUnitUpper 2)
    (readoutEight_logUnit_enclosed 2 (by norm_num))
  have hr : 0 < (r : ℝ) := by
    have h := zero_lt_one.trans_le hx
    exact_mod_cast h
  have hExp : 0 < (2 : ℝ) ^ shift := zpow_pos (by norm_num) _
  have hEq : (x : ℝ) = (r : ℝ) * (2 : ℝ) ^ shift := by
    simp [r, hExp.ne']
  have hLog : Real.log x = Real.log r + (shift : ℝ) * Real.log 2 := by
    rw [hEq, Real.log_mul hr.ne' hExp.ne', Real.log_zpow]
  rw [hLog]
  push_cast at hBoundTwo
  unfold readoutEightLogBounds
  push_cast
  exact ⟨add_le_add hEnclosure.1 hBoundTwo.1, add_le_add hEnclosure.2 hBoundTwo.2⟩

end PEPSProofs.ReadoutBorn
