import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A Schur estimate for the perturbation of the tube map in
`app:separatortubes`. In the expansion by sets of perturbed sites, absolute
row and column sums control the operator norm independently of both dimensions. -/

namespace PEPSProofs.SignedLocalProduct

open Finset

/-- A common bound on the absolute row and column sums bounds the Euclidean
operator norm of a rectangular complex matrix. -/
theorem matrix_schur_bound {P B : Type*} [Fintype P] [Fintype B] [DecidableEq B]
    (M : Matrix P B ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ p, (∑ b, ‖M p b‖) ≤ C) (hcol : ∀ b, (∑ p, ‖M p b‖) ≤ C) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg x))
  change ‖M.toEuclideanLin x‖ ^ 2 ≤ _
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq x]
  calc
    _ ≤ ∑ p, C * ∑ b, ‖M p b‖ * ‖x b‖ ^ 2 := by
      refine sum_le_sum fun p _ ↦ ?_
      calc
        ‖∑ b, M p b * x b‖ ^ 2 ≤ (∑ b, ‖M p b * x b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ b, ‖M p b‖) * ∑ b, ‖M p b‖ * ‖x b‖ ^ 2 := by
          refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ ↦ norm_nonneg _)
            (fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun b _ ↦ ?_
          rw [norm_mul, mul_pow, sq ‖M p b‖, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hrow p)
          (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
    _ = C * ∑ b, (∑ p, ‖M p b‖) * ‖x b‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [sum_mul]
    _ ≤ C * ∑ b, C * ‖x b‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ ?_) hC
      exact mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, ← mul_assoc, sq]

end PEPSProofs.SignedLocalProduct
