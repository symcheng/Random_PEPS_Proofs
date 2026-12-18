import PEPSProofs.BiasConstantPartialBounds
import PEPSProofs.BiasConstantRowEndpoints
import Mathlib.Tactic.FieldSimp

/-! The local 1.056 certificate of `bias:prop:partialsix` for the
enumerated four-replica spin model. -/

noncomputable section

namespace PEPSProofs.BiasConstant.PartialSpin

theorem w_pos (x : Spin) : 0 < w x := by
  exact zero_lt_one.trans_le (w_ge x)

def model : WickModel Spin where
  A := cost
  w := w
  g := gauge
  B x y := mult x y / (w x * w y)
  A_nonneg x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  w_nonneg x := (w_pos x).le
  g_pos := gauge_pos
  B_nonneg x y := div_nonneg (Nat.cast_nonneg _) (mul_pos (w_pos x) (w_pos y)).le
  B_le x y := (div_le_one (mul_pos (w_pos x) (w_pos y))).mpr (mult_bound x y)
  B_symm x y := by rw [mult, mult, overlap_comm, mul_comm]

theorem mult_eq (x y : Spin) : mult x y = model.B x y * (model.w x * model.w y) := by
  exact (div_mul_cancel₀ _ (mul_pos (w_pos x) (w_pos y)).ne').symm

private theorem term_eq (x y : Spin) {j : ℕ} (hj : j = 0 ∨ j = 3) :
    mult x y * model.A y * hi y ^ 3 * model.g y ^ j =
      (term (data x) (data y) (decide (j = 3)) : ℝ) / ((denom : ℝ) * (scale : ℝ) ^ 3) := by
  have hu := raw_hi_pos y
  change mult x y * cost y * hi y ^ 3 * gauge y ^ j = _
  rcases hj with rfl | rfl <;>
    simp [term, mult, cost, hi, gauge, div_eq_mul_inv] <;>
    field_simp

private theorem scaled_row (x : Spin) (b : Bool) :
    (∑ y : Spin, (term (data x) (data y) b : ℝ)) / ((denom : ℝ) * (scale : ℝ) ^ 3) ≤
      1.056 * lo x * gauge x := by
  have hu := raw_hi_pos x
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  have hd : (0 : ℝ) < denom := by norm_num [denom]
  have h : 125 * ((data x).hi : ℝ) * (∑ y : Spin, (term (data x) (data y) b : ℝ)) ≤
      132 * ((data x).lo : ℝ) * (data x).q * denom * (scale : ℝ) ^ 2 := by
    exact_mod_cast integer_row x b
  rw [lo, gauge, show (1.056 : ℝ) = 132 / 125 by norm_num]
  field_simp
  linarith only [h]

theorem endpoints : model.EndpointTests mult lo hi := by
  intro x j hj
  simp_rw [fun y ↦ term_eq x y hj, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact scaled_row x (decide (j = 3))

/-- All 1960 local row bounds, including the square-root enclosures. -/
theorem rows : model.Rows := by
  exact model.rows_of_endpoints mult lo hi mult_eq w_ge
    (fun x ↦ (rounding x).1) (fun x ↦ (rounding x).2) endpoints

end PEPSProofs.BiasConstant.PartialSpin
