import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Rational upper enclosures for the logarithms in
`bias:eq:contourcriterion`. The exponent is divided by eight so that
the same absolute exponential remainder applies to every input. -/

noncomputable section

namespace PEPSProofs.BiasConstant

private def expLower (t : ℝ) : ℝ :=
  (∑ m ∈ Finset.range 10, t ^ m / m.factorial) - |t| ^ 10 * (11 / (3628800 * 10))

private theorem log_certificate {x y : ℝ} (hx : 0 < x) (hy : |y / 8| ≤ 1)
    (hp : 0 ≤ expLower (y / 8)) (hc : x ≤ expLower (y / 8) ^ 8) :
    Real.log x ≤ y := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound hy (n := 10) (by decide))).2
  have hl : expLower (y / 8) ≤ Real.exp (y / 8) := by
    unfold expLower
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_succ, Nat.cast_zero] at h
    linarith
  apply (Real.log_le_iff_le_exp hx).mpr
  refine (hc.trans (pow_le_pow_left₀ hp hl 8)).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

private theorem log_lower_certificate {x y : ℝ} (hx : 0 < x) (hy : |-y / 8| ≤ 1)
    (hp : 0 ≤ expLower (-y / 8)) (hc : x⁻¹ ≤ expLower (-y / 8) ^ 8) :
    y ≤ Real.log x := by
  have h := log_certificate (inv_pos.mpr hx) hy hp hc
  rwa [Real.log_inv, neg_le_neg_iff] at h

private theorem log_base : Real.log (25 * 1.056 / (4 * 1152)) ≤ -5.162184 := by
  apply log_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_deletion : Real.log (1.368) ≤ 0.313351 := by
  apply log_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_area : Real.log (4.526) ≤ 1.509839 := by
  apply log_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_turn : Real.log (1.05) ≤ 0.048791 := by
  apply log_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_row : -0.644358 ≤ Real.log (21 / 40) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_target : -0.010051 ≤ Real.log (0.99) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_edge : 1.609437 ≤ Real.log (5) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_z : -0.755023 ≤ Real.log (0.47) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_vacant : -0.510826 ≤ Real.log (3 / 5) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_A : Real.log (21 / 16) ≤ 0.271934 := by
  apply log_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_C : -0.233616 ≤ Real.log (19 / 24) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_J : 0.130052 ≤ Real.log (41 / 36) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_bias : Real.log (41 / 60) ≤ -0.380772 := by
  apply log_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

private theorem log_y : -0.470004 ≤ Real.log (5 / 8) := by
  apply log_lower_certificate <;> norm_num [expLower, Finset.sum_range_succ, Nat.factorial]

/-- The contribution independent of the perimeter, including the target rate. -/
theorem log_area_rate :
    (3 / 11 : ℝ) * Real.log (25 * 1.056 / (4 * 1152)) + (8 / 11) * Real.log 1.368 +
      0.671 * Real.log 4.526 + 0.095 * Real.log 1.05 - 0.234 * Real.log (21 / 40) ≤
        Real.log 0.99 := by
  linarith only [log_base, log_deletion, log_area, log_turn, log_row, log_target]

/-- The boundary charge absorbs the entire excess-neighbor charge.
The inequality also covers the degenerate boundary of a full torus. -/
theorem log_boundary_rate (b k : ℝ) (hb : 0 ≤ b) (hk : 0 ≤ k) (h : 4 * k ≤ 3 * b) :
    b * ((-3 / 22 : ℝ) * Real.log 5 - 0.095 * Real.log 0.47 +
      0.234 * (-Real.log (3 / 5) + Real.log (21 / 16) / 4 -
        Real.log (19 / 24) / 2 - Real.log (41 / 36) / 2)) +
    k * (-(2 * 0.095) * Real.log (5 / 8) + 0.234 * Real.log (41 / 60)) ≤ 0 := by
  have he : (-3 / 22 : ℝ) * Real.log 5 - 0.095 * Real.log 0.47 +
      0.234 * (-Real.log (3 / 5) + Real.log (21 / 16) / 4 -
        Real.log (19 / 24) / 2 - Real.log (41 / 36) / 2) ≤ -0.00018 := by
    linarith only [log_edge, log_z, log_vacant, log_A, log_C, log_J]
  have hi : -(2 * 0.095) * Real.log (5 / 8) + 0.234 * Real.log (41 / 60) ≤ 0.00021 := by
    linarith only [log_y, log_bias]
  refine (add_le_add (mul_le_mul_of_nonneg_left he hb)
    (mul_le_mul_of_nonneg_left hi hk)).trans ?_
  linarith only [h, hb]

end PEPSProofs.BiasConstant
