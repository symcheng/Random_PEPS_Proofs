import PEPSProofs.SignedLocalProductClosePair
import PEPSProofs.SignedLocalProductLimit
import PEPSProofs.SignedLocalProductRatio

/-! The random-minor argument of `thm:signedlocalproducts`, from the Gram
comparison to a uniform bound on the conditional success probability. -/

namespace PEPSProofs.SignedLocalProduct

open Filter Asymptotics
open scoped BigOperators Nat

/-- A single constant works for all tube counts and all complex tables
of rank at most K. The only input about Z is the Gram comparison. -/
theorem minor_bound_of_tube_ratio {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K t : ℕ), 1 ≤ t →
      ∀ (A : Matrix (Fin t → Bool) (Fin t → Bool) ℂ), A.rank ≤ K →
      ∀ (Z : (Fin t → Bool) → (Fin t → Bool) → ℝ) (C₀ : ℝ), 0 < C₀ →
      (∀ x y, (1 - 1 / (10 * (t : ℝ))) ^ t ≤
        Z x y / (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2) ∧
        Z x y / (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2) ≤
          (1 + 1 / (10 * (t : ℝ))) ^ t) →
      (𝔼 x, 𝔼 y, accurate A Z ε x y) ^ ((K+1) ^ 2) ≤
        D * ((K+1)! : ℝ) ^ 2 * (1 + ((K+1 : ℕ) : ℝ) * Real.log (K+1 : ℕ)) / Real.sqrt t := by
  obtain ⟨D, hD, hB⟩ := minorThreshold_bound ε
  refine ⟨D, hD, ?_⟩
  intro K t ht A hA Z C₀ hC₀ hZ
  obtain ⟨C, hC, hz⟩ := exponential_table_of_tube_ratio ht Z hC₀ hZ
  have hU : 0 ≤ (1 + |minorThreshold (K+1) ε|) * 2 / Real.sqrt t := by positivity
  refine (conditional_accuracy_bound A hA Z hC hε hε' hz hU (closePair_le ε ht)).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hB (K+1) (Nat.succ_pos _))
    (sq_nonneg ((K+1)! : ℝ))).trans_eq (by ring)

/-- The number of columns and the table can vary with all the information
that is fixed before revealing the endpoint signs. The minor estimate
is uniform in the normalization and the entries. -/
theorem uniform_accuracy_lt (K t : ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (hsmall : (fun n ↦ ((K n + 1 : ℕ) : ℝ) ^ 2) =o[atTop] (fun n ↦ Real.log (t n)))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ∀ (A : Matrix (Fin (t n) → Bool) (Fin (t n) → Bool) ℂ), A.rank ≤ K n →
      ∀ (Z : (Fin (t n) → Bool) → (Fin (t n) → Bool) → ℝ) (C₀ : ℝ), 0 < C₀ →
      (∀ x y, (1 - 1 / (10 * (t n : ℝ))) ^ t n ≤
        Z x y / (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2) ∧
        Z x y / (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2) ≤
          (1 + 1 / (10 * (t n : ℝ))) ^ t n) →
      (𝔼 x, 𝔼 y, accurate A Z ε x y) < δ := by
  obtain ⟨D, hD, hbound⟩ := minor_bound_of_tube_ratio hε hε'
  have hl := eventually_lt_of_minor_bound (fun n ↦ K n + 1) t hD hδ
    (Eventually.of_forall fun n ↦ Nat.succ_pos _) ht hsmall
  filter_upwards [ht, hl] with n hn hlt
  intro A hA Z C₀ hC₀ hZ
  exact hlt _ (hbound _ _ hn A hA Z C₀ hC₀ hZ)

end PEPSProofs.SignedLocalProduct
