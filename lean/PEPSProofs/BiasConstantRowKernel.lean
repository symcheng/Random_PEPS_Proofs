import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Cyclic Markov rows from `fd:sec:sevencount`, specialized to the first four
rows of the bias count table with α = 2/5 and a = 21/40. -/

noncomputable section

namespace PEPSProofs.BiasConstant

/-- The state `true` is occupied. The first argument is the source state. -/
def rowKernel : Matrix Bool Bool ℝ :=
  Matrix.of fun x y ↦
    if x then (if y then 21 / 40 else 19 / 40) else (if y then 19 / 60 else 41 / 60)

theorem rowKernel_pos (x y : Bool) : 0 < rowKernel x y := by
  cases x <;> cases y <;> norm_num [rowKernel]

/-- After `j` steps the correction to the stationary mass is the initial
deviation times `(a - c)^j`. -/
theorem rowKernel_pow_apply (j : ℕ) (x y : Bool) :
    (rowKernel ^ j) x y = (if y then 2 / 5 else 3 / 5) +
      (5 / 24) ^ j * ((if x = y then 1 else 0) - (if y then 2 / 5 else 3 / 5)) := by
  induction j generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_bool, ih, ih, pow_succ]
    cases x <;> cases y <;> norm_num [rowKernel] <;> ring

theorem rowKernel_pow_false_false (j : ℕ) :
    (rowKernel ^ j) false false = 3 / 5 + 2 / 5 * (5 / 24) ^ j := by
  rw [rowKernel_pow_apply]
  norm_num
  ring

/-- An empty-to-empty gap contributes at least the empty marginal. -/
theorem rowKernel_pow_false_false_ge (j : ℕ) : 3 / 5 ≤ (rowKernel ^ j) false false := by
  rw [rowKernel_pow_false_false]
  exact le_add_of_nonneg_right (by positivity)

/-- The normalizing constant for a cyclic row of length `L`. -/
theorem rowKernel_trace (L : ℕ) : Matrix.trace (rowKernel ^ L) = 1 + (5 / 24) ^ L := by
  rw [Matrix.trace, Fintype.sum_bool]
  norm_num [Matrix.diag_apply, rowKernel_pow_apply]
  ring

/-- The cyclic row normalization costs at most `2^(1/L)` per row.
Apply Bernoulli's inequality first to the reciprocal of `a - c` and
then to the reciprocal of the trace. -/
theorem rowKernel_trace_pow_le_two {L : ℕ} (hL : 1 ≤ L) :
    (Matrix.trace (rowKernel ^ L)) ^ L ≤ 2 := by
  rw [rowKernel_trace]
  set t : ℝ := (5 / 24) ^ L
  have ht : 0 ≤ t := by positivity
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hsmall : (L : ℝ) * t ≤ 1 / 2 := by
    rw [show t = ((24 / 5 : ℝ) ^ L)⁻¹ by rw [← inv_pow]; norm_num [t],
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 24 / 5) L]
  have hinv : 1 - t ≤ (1 + t)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  rw [← inv_le_inv₀ (by positivity) (by positivity), ← inv_pow]
  refine le_trans ?_ (one_add_mul_sub_le_pow (le_trans (by norm_num : (-1 : ℝ) ≤ 0)
    (by positivity)) L)
  linarith [mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ (L : ℝ))]

end PEPSProofs.BiasConstant
