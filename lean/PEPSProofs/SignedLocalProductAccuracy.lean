import PEPSProofs.SignedLocalProductScores
import PEPSProofs.SignedLocalProductSampling

/-! Combine the two Jensen bounds, the rank obstruction and the union
bound for the conditional sign table in `thm:signedlocalproducts`. -/

namespace PEPSProofs.SignedLocalProduct

open Finset Equiv
open scoped BigOperators Nat

noncomputable section

variable {t q : ℕ}

local notation "Signs" => Fin t → Bool

/-- Indicator of an accurate entry, with exactly the strict threshold
in the success event. -/
def accurate (A : Matrix (Signs) (Signs) ℂ) (Z : (Signs) → (Signs) → ℝ)
    (ε : ℝ) (x y : Signs) : ℝ :=
  if ‖A x y / (Z x y : ℂ) - 1‖ < ε then 1 else 0

/-- Indicator for one pair in the union bound. Equal permutations are
excluded even when two sampled rows or columns happen to coincide. -/
def closePair (ε : ℝ) (π σ : Perm (Fin q)) (x y : Fin q → (Signs)) : ℝ :=
  if π ≠ σ ∧ |(∑ i, signInner (x i) (y (π i))) - ∑ i, signInner (x i) (y (σ i))| ≤
      minorThreshold q ε then 1 else 0

private theorem closePair_nonneg (ε : ℝ) (π σ : Perm (Fin q)) (x y : Fin q → (Signs)) :
    0 ≤ closePair ε π σ x y := by
  unfold closePair
  split <;> norm_num

private theorem minor_union_bound {K : ℕ}
    (A : Matrix (Signs) (Signs) ℂ) (hA : A.rank ≤ K) (Z : (Signs) → (Signs) → ℝ)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε' : ε < 1)
    (hZ : ∀ x y, ∃ e : ℝ, |e| ≤ 1 ∧ Z x y = C * Real.exp (tubeSlope * signInner x y + e))
    (x y : Fin (K+1) → (Signs)) :
    (∏ i, ∏ j, accurate A Z ε (x i) (y j)) ≤
      ∑ π, ∑ σ, closePair ε π σ x y := by
  classical
  by_cases hGood : ∀ i j, ‖A (x i) (y j) / (Z (x i) (y j) : ℂ) - 1‖ < ε
  · obtain ⟨π,σ,hne,hscore⟩ := accurate_minor_close_scores A hA Z hC hε hε' hZ x y hGood
    have hOne : closePair ε π σ x y = 1 := ite_eq_left (And.intro hne hscore)
    calc
      _ = closePair ε π σ x y := by simp [accurate, hGood, hOne]
      _ ≤ ∑ τ, closePair ε π τ x y :=
        single_le_sum (fun τ _ ↦ closePair_nonneg ε π τ x y) (mem_univ σ)
      _ ≤ _ := single_le_sum (fun ρ _ ↦ sum_nonneg fun τ _ ↦ closePair_nonneg ε ρ τ x y) (mem_univ π)
  · push Not at hGood
    obtain ⟨i,j,hbad⟩ := hGood
    have hz : accurate A Z ε (x i) (y j) = 0 := ite_eq_right (not_lt.mpr hbad)
    rw [prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) hz)]
    exact sum_nonneg fun π _ ↦ sum_nonneg fun σ _ ↦ closePair_nonneg ε π σ x y

set_option maxHeartbeats 600000 in
/-- Uniform accuracy on a conditioned table is controlled by just the
pairwise small-ball estimate. The factorial counts permutations of the
sampled indices, not permutations of the full set of sign vectors. -/
theorem conditional_accuracy_bound {K : ℕ}
    (A : Matrix (Signs) (Signs) ℂ) (hA : A.rank ≤ K) (Z : (Signs) → (Signs) → ℝ)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε' : ε < 1)
    (hZ : ∀ x y, ∃ e : ℝ, |e| ≤ 1 ∧ Z x y = C * Real.exp (tubeSlope * signInner x y + e))
    {U : ℝ} (hU : 0 ≤ U)
    (hPair : ∀ π σ : Perm (Fin (K+1)), π ≠ σ →
      (𝔼 y : Fin (K+1) → (Signs), 𝔼 x : Fin (K+1) → (Signs), closePair ε π σ x y) ≤ U) :
    (𝔼 x, 𝔼 y, accurate A Z ε x y) ^ ((K+1) ^ 2) ≤ (((K+1)! : ℝ) ^ 2) * U := by
  classical
  have hNonneg (x y : Signs) : 0 ≤ accurate A Z ε x y := by
    unfold accurate
    split <;> norm_num
  refine (random_minor_lower_bound (K+1) _ hNonneg).trans ?_
  calc
    _ ≤ 𝔼 y : Fin (K+1) → (Signs), 𝔼 x : Fin (K+1) → (Signs),
          ∑ π, ∑ σ, closePair ε π σ x y :=
        expect_le_expect fun y _ ↦ expect_le_expect fun x _ ↦
          minor_union_bound A hA Z hC hε hε' hZ x y
    _ ≤ ∑ _π : Perm (Fin (K+1)), ∑ _σ : Perm (Fin (K+1)), U := by
      simp_rw [expect_sum_comm]
      refine sum_le_sum fun π _ ↦ sum_le_sum fun σ _ ↦ ?_
      by_cases he : π = σ
      · subst σ
        simpa [closePair] using hU
      · exact hPair π σ he
    _ = _ := by
      rw [sq, mul_assoc]
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end

end PEPSProofs.SignedLocalProduct
