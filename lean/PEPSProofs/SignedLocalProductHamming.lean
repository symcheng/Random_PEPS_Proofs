import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-! Averaging the inverse square root of one plus the number of unequal
column signs in the random-minor argument of `thm:signedlocalproducts`. -/

namespace PEPSProofs.SignedLocalProduct

open Finset
open scoped BigOperators

/-- Multiplication by `t + 1` turns the weighted sum into the next row of
Pascal's triangle with the first entry omitted. -/
private theorem weighted_choose_sum_le (t : ℕ) :
    ((t : ℝ) + 1) * (∑ k ∈ range (t + 1), (t.choose k : ℝ) * (1 / ((k : ℝ) + 1))) ≤
      2 ^ (t + 1) := by
  rw [mul_sum]
  calc
    _ = ∑ k ∈ range (t + 1), ((t + 1).choose (k + 1) : ℝ) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, mul_one_div, div_eq_iff (by positivity)]
      exact_mod_cast Nat.add_one_mul_choose_eq t k
    _ ≤ 2 ^ (t + 1) := by
      have h := Nat.sum_range_choose (t + 1)
      rw [sum_range_succ'] at h
      exact_mod_cast (Nat.le_add_right _ _).trans_eq h

/-- A column is determined by the set of coordinates on which it differs from `y`. -/
private def mismatchEquiv {t : ℕ} (y : Fin t → Bool) : (Fin t → Bool) ≃ Finset (Fin t) where
  toFun z := univ.filter fun j ↦ y j ≠ z j
  invFun s j := if j ∈ s then !(y j) else y j
  left_inv z := by
    funext j
    simp only [mem_filter, mem_univ, true_and]
    cases y j <;> cases z j <;> decide
  right_inv s := by
    ext j
    by_cases hj : j ∈ s <;> simp [hj]

/-- Averaging the reciprocal over a uniform column gives a bound valid even at `t = 0`. -/
theorem expect_inv_hamming_le {t : ℕ} (y : Fin t → Bool) :
    (𝔼 z : Fin t → Bool, 1 / (((univ.filter fun j ↦ y j ≠ z j).card : ℝ) + 1)) ≤
      2 / ((t : ℝ) + 1) := by
  refine le_of_eq_of_le (Fintype.expect_equiv (mismatchEquiv y) _
    (fun s ↦ 1 / ((s.card : ℝ) + 1)) (fun _ ↦ rfl)) ?_
  rw [Fintype.expect_eq_sum_div_card, ← powerset_univ,
    sum_powerset_apply_card (fun k ↦ 1 / ((k : ℝ) + 1)), card_univ,
    Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ ((t : ℝ) + 1), ← pow_succ']
  simpa only [nsmul_eq_mul] using weighted_choose_sum_le t

/-- The inverse-square-root factor in the close-score estimate, averaged
over one column with the other column fixed. -/
theorem expect_inv_sqrt_hamming_le {t : ℕ} (ht : 1 ≤ t) (y : Fin t → Bool) :
    (𝔼 z : Fin t → Bool, 1 / Real.sqrt (((univ.filter fun j ↦ y j ≠ z j).card : ℝ) + 1)) ≤
      2 / Real.sqrt t := by
  let m (z : Fin t → Bool) := ((univ.filter fun j ↦ y j ≠ z j).card : ℝ) + 1
  have hm (z : Fin t → Bool) : 0 ≤ m z := by unfold m; positivity
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t from ht)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 𝔼 z, 1 / m z := by
      simpa only [mul_one, div_pow, one_pow, Real.sq_sqrt (hm _), Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ (fun z ↦ 1 / Real.sqrt (m z)) (fun _ ↦ 1)
    _ ≤ 2 / ((t : ℝ) + 1) := expect_inv_hamming_le y
    _ ≤ (2 / Real.sqrt t) ^ 2 := by
      rw [div_pow, Real.sq_sqrt ht'.le, div_le_div_iff₀ (by positivity) ht']
      linarith

end PEPSProofs.SignedLocalProduct
