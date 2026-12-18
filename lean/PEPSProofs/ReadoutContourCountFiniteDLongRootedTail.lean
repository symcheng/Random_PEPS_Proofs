import PEPSProofs.ReadoutContourCountFiniteDLongRootedClosure
import PEPSProofs.ReadoutContourCountFiniteDLongChecker

/-! A contour series bound from checked transition data, using the
eight-turn closure cap and the exact directed rooting divisor. -/

namespace PEPSProofs.ReadoutBorn.ContourMemoryData

open scoped BigOperators

variable {n : ℕ} (data : ContourMemoryData n)

/-- The coefficient bound is a consequence of the Boolean checker,
rather than an additional assumption about any contour count. -/
theorem rooted_coefficient_le_of_check (h : data.check = true) (k : ℕ) :
    (elementaryPolygonCount (k + 3) : ℝ) ≤
      (2 * 234) * (data.weight data.start : ℝ) *
        (((data.numerator : ℝ) / data.denominator) ^ (2 * k + 1)) / (2 * (k : ℝ) + 10) :=
  (data.toAutomaton h).elementaryPolygonCount_le_rooted_with_completion (fun s ↦ (data.weight s : ℝ))
    data.rate_nonnegative (data.weight_ge_one_of_check h) (data.row_le_of_check h) k

/-- A geometric remainder with both the endpoint and directed rooting
factors, suitable for combination with a checked finite weighted prefix. -/
theorem polygonSeries_prefix_tail_rooted_of_check (h : data.check = true) {z : ℝ} (hz : 0 ≤ z)
    (hSubcritical : ((data.numerator : ℝ) / data.denominator) * z < 1) (K : ℕ) :
    let rate := (data.numerator : ℝ) / data.denominator
    let base := (rate * z) ^ 2
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) ∧
      elementaryPolygonSeries z ≤
        (∑ k ∈ Finset.range (K + 3), (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) +
        ((2 * 234) * (data.weight data.start : ℝ) * rate * z ^ 10 * base ^ K) /
          ((2 * (K : ℝ) + 10) * (1 - base)) := by
  let rate := (data.numerator : ℝ) / data.denominator
  let base := (rate * z) ^ 2
  let amp := (2 * 234) * (data.weight data.start : ℝ) * rate * z ^ 10
  let a (k : ℕ) := (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)
  have hRate := data.rate_nonnegative
  have hBase : base < 1 := by
    dsimp only [base]
    simpa only [one_pow] using pow_lt_pow_left₀ hSubcritical (mul_nonneg hRate hz) (show 2 ≠ 0 by decide)
  have hSumm : Summable a := (data.polygonSeries_prefix_tail_of_check h hz hSubcritical 0).1
  have hDen : (0 : ℝ) < 2 * (K : ℝ) + 10 := by positivity
  have hTerm (k : ℕ) : a (k + 3) ≤ amp * base ^ k / (2 * (k : ℝ) + 10) := by
    calc
      _ ≤ ((2 * 234) * (data.weight data.start : ℝ) * rate ^ (2 * k + 1) / (2 * (k : ℝ) + 10)) *
          z ^ (2 * (k + 3) + 4) :=
        mul_le_mul_of_nonneg_right (data.rooted_coefficient_le_of_check h k) (pow_nonneg hz _)
      _ = _ := by
        dsimp only [amp, base]
        rw [show 2 * (k + 3) + 4 = 2 * k + 10 by omega, pow_add z, pow_add rate,
          pow_mul rate, pow_mul z, mul_pow, mul_pow, div_mul_eq_mul_div]
        ring
  let bound := amp * base ^ K / (2 * (K : ℝ) + 10)
  have hDominates (k : ℕ) : a (k + (K + 3)) ≤ bound * base ^ k := by
    rw [← Nat.add_assoc]
    refine (hTerm (k + K)).trans ?_
    calc
      _ ≤ amp * base ^ (k + K) / (2 * (K : ℝ) + 10) := by
        apply div_le_div_of_nonneg_left (by dsimp only [amp, base]; positivity) hDen
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) k]
      _ = _ := by rw [pow_add]; dsimp only [bound]; ring
  have hGeom : Summable (fun k : ℕ ↦ bound * base ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hBase).mul_left _
  have hTail := ((summable_nat_add_iff (K + 3)).mpr hSumm).tsum_le_tsum hDominates hGeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hBase, ← div_eq_mul_inv] at hTail
  refine ⟨hSumm, ?_⟩
  change (∑' k, a k) ≤ (∑ k ∈ Finset.range (K + 3), a k) +
    amp * base ^ K / ((2 * (K : ℝ) + 10) * (1 - base))
  rw [← hSumm.sum_add_tsum_nat_add (K + 3)]
  exact add_le_add_right (by simpa only [bound, div_div] using hTail) _

end PEPSProofs.ReadoutBorn.ContourMemoryData
