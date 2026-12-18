import PEPSProofs.BiasConstantTreeKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only the endpoints j = 0,3 at degree four are needed in the
finite partial Wick test. The comparison uses the same lower and upper
square-root enclosures as `bias_partial_wick_check.py`. -/

noncomputable section

namespace PEPSProofs.BiasConstant

/-- Convexity at the two interior integer exponents, without logarithms. -/
private theorem power_chord {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : j ≤ 3) :
    3 * x ^ j ≤ (3 - (j : ℝ)) + (j : ℝ) * x ^ 3 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
    linarith only [mul_nonneg (sq_nonneg (x - 1)) (by linarith : 0 ≤ x + 2)]
  · norm_num
    linarith only [mul_nonneg (sq_nonneg (x - 1)) (by linarith : 0 ≤ 2 * x + 1)]
  · norm_num

variable {S : Type*} [Fintype S]

private theorem weighted_chord (a g : S → ℝ) (ha : ∀ y, 0 ≤ a y) (hg : ∀ y, 0 ≤ g y)
    {b : ℝ} (h₀ : ∑ y, a y ≤ b) (h₃ : ∑ y, a y * g y ^ 3 ≤ b)
    {j : ℕ} (hj : j ≤ 3) : (∑ y, a y * g y ^ j) ≤ b := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
  calc
    _ ≤ ∑ y, ((3 - j : ℝ) * a y + (j : ℝ) * (a y * g y ^ 3)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (power_chord (hg y) hj) (ha y)]
    _ = (3 - j : ℝ) * (∑ y, a y) + (j : ℝ) * (∑ y, a y * g y ^ 3) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (3 - j : ℝ) * b + (j : ℝ) * b :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hj'))
        (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))
    _ = 3 * b := by ring

variable (M : WickModel S)

/-- Unnormalized edge multiplicity C and rounded weights lo, hi.
All quantities in the two tests can be rational. -/
def WickModel.EndpointTests (C : S → S → ℝ) (lo hi : S → ℝ) : Prop :=
  ∀ x, ∀ j : ℕ, j = 0 ∨ j = 3 →
    (∑ y, C x y * M.A y * hi y ^ 3 * M.g y ^ j) ≤ 1.056 * lo x * M.g x

omit [Fintype S] in
private theorem WickModel.charge_bound (C : S → S → ℝ) (hi : S → ℝ)
    (hc : ∀ x y, C x y = M.B x y * (M.w x * M.w y))
    (hw : ∀ y, 1 ≤ M.w y) (hu : ∀ y, M.w y ≤ hi y)
    (x y : S) {d : ℕ} (hd : d ≤ 4) (j : ℕ) :
    M.w x * (M.B x y * M.charge d j y) ≤ C x y * M.A y * hi y ^ 3 * M.g y ^ j := by
  have h : M.w y ^ d ≤ M.w y * hi y ^ 3 := by
    refine (pow_le_pow_right₀ (hw y) hd).trans ?_
    rw [show 4 = 3 + 1 from rfl, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M.w_nonneg y) (hu y) _) (M.w_nonneg y)
  rw [charge, hc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (M.A_nonneg y))
      (pow_nonneg (M.g_pos y).le j)) (M.B_nonneg x y)) (M.w_nonneg x)).trans_eq ?_
  ring

/-- Two inequalities per state suffice for all ten degree and child cases. -/
theorem WickModel.rows_of_endpoints (C : S → S → ℝ) (lo hi : S → ℝ)
    (hc : ∀ x y, C x y = M.B x y * (M.w x * M.w y))
    (hw : ∀ y, 1 ≤ M.w y) (hl : ∀ y, lo y ≤ M.w y) (hu : ∀ y, M.w y ≤ hi y)
    (ht : M.EndpointTests C lo hi) : M.Rows := by
  intro x d j hj hd
  let a := fun y ↦ C x y * M.A y * hi y ^ 3
  have ha (y : S) : 0 ≤ a y := by
    unfold a
    rw [hc]
    exact mul_nonneg (mul_nonneg (mul_nonneg (M.B_nonneg _ _)
      (mul_nonneg (M.w_nonneg _) (M.w_nonneg _))) (M.A_nonneg _))
      (pow_nonneg ((M.w_nonneg _).trans (hu _)) _)
  have h₀ : ∑ y, a y ≤ 1.056 * lo x * M.g x := by
    simpa only [a, pow_zero, mul_one] using ht x 0 (.inl rfl)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (hw x))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun y _ ↦ M.charge_bound C hi hc hw hu x y hd j)).trans ?_
  refine (weighted_chord a M.g ha (fun y ↦ (M.g_pos y).le) h₀ (ht x 3 (.inr rfl))
    (show j ≤ 3 by omega)).trans ?_
  rw [mul_left_comm (M.w x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl x) (by norm_num))
    (M.g_pos x).le

end PEPSProofs.BiasConstant
