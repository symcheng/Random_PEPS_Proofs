import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-! The two Jensen inequalities for random minors in `thm:signedlocalproducts`.
The draws are functions on Fin q, so the sampling is with replacement. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem expect_power_le [Nonempty X] (q : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, f x) ^ q ≤ 𝔼 x, f x ^ q := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have hw : ∑ _x : X, (Fintype.card X : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]
  have h := (convexOn_pow (𝕜 := ℝ) q).map_sum_le (p := f)
    (fun _ _ ↦ by positivity) hw (fun x _ ↦ hf x)
  simpa only [Fintype.expect_eq_sum_div_card, smul_eq_mul, ← mul_sum, div_eq_inv_mul] using h

private theorem expect_power (q : ℕ) (f : X → ℝ) :
    (𝔼 x, f x) ^ q = 𝔼 x : Fin q → X, ∏ i, f (x i) := by
  simpa only [Fintype.piFinset_univ] using Finset.expect_pow univ f q

/-- Two applications of Jensen bound the chance of sampling an entirely
accurate minor from below when f is the zero-one accuracy table. -/
theorem random_minor_lower_bound [Nonempty X] [Nonempty Y] (q : ℕ) (f : X → Y → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) :
    (𝔼 x, 𝔼 y, f x y) ^ (q ^ 2) ≤
      𝔼 y : Fin q → Y, 𝔼 x : Fin q → X, ∏ i, ∏ j, f (x i) (y j) := by
  classical
  let g (x : X) (y : Fin q → Y) := ∏ j, f x (y j)
  have hg (x y) : 0 ≤ g x y := prod_nonneg fun _ _ ↦ hf _ _
  have hFirst : (𝔼 x, 𝔼 y, f x y) ^ q ≤ 𝔼 y, 𝔼 x, g x y := by
    rw [← expect_comm univ univ g]
    refine (expect_power_le q (fun x ↦ 𝔼 y, f x y)
      (fun x ↦ expect_nonneg fun y _ ↦ hf x y)).trans_eq ?_
    exact expect_congr rfl fun x _ ↦ expect_power q (f x)
  rw [sq, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (expect_nonneg fun x _ ↦
    expect_nonneg fun y _ ↦ hf x y) _) hFirst q).trans ?_
  refine (expect_power_le q (fun y ↦ 𝔼 x, g x y)
    (fun y ↦ expect_nonneg fun x _ ↦ hg x y)).trans_eq ?_
  exact expect_congr rfl fun y _ ↦ expect_power q (fun x ↦ g x y)

end PEPSProofs.SignedLocalProduct
