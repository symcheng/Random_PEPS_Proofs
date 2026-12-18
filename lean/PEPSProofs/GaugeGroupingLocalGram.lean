import PEPSProofs.GaugeGroupingComparison
import QICLean.Algebra.MatrixAux
import Mathlib.Analysis.Matrix.Order

/-! The local operator bound gives the matrix order used by the exterior comparison. -/

open scoped BigOperators Matrix MatrixOrder ComplexOrder InnerProductSpace

namespace PEPSProofs.GaugeGrouping

variable {I P R : Type*} [Fintype I] [Fintype P] [Fintype R] [DecidableEq I]

private theorem matrix_gram_comp_of_vectorwise (C B : Matrix P I ℂ)
    (h : ∀ x : EuclideanSpace ℂ I,
      2 * ‖C.toEuclideanLin x‖ ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2) :
    (Bᴴ * B - (2 : ℂ) • (Cᴴ * C)).PosSemidef := by
  have hCLM := gram_sub_two_gram_isPositive C.toEuclideanLin.toContinuousLinearMap
    B.toEuclideanLin.toContinuousLinearMap h
  have hmap (A : Matrix P I ℂ) :
      (Aᴴ * A).toEuclideanLin =
        (A.toEuclideanLin.toContinuousLinearMap.adjoint.comp
          A.toEuclideanLin.toContinuousLinearMap).toLinearMap := by
    classical
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_eq_toCLM_adjoint]
    rfl
  apply Matrix.isPositive_toEuclideanLin_iff.mp
  rw [map_sub, map_smul, hmap B, hmap C]
  have hpos := hCLM.toLinearMap
  change ((B.toEuclideanLin.toContinuousLinearMap.adjoint.comp
    B.toEuclideanLin.toContinuousLinearMap).toLinearMap - (2 : ℂ) •
      (C.toEuclideanLin.toContinuousLinearMap.adjoint.comp
        C.toEuclideanLin.toContinuousLinearMap).toLinearMap).IsPositive
  exact_mod_cast hpos

/-- Summing the recorded Gram over all choices preserves the comparison once one
recorded tuple dominates twice the coherent Gram. -/
theorem localGram_le_sum_of_uniform_bound (C : Matrix P I ℂ) (B : R → Matrix P I ℂ) (r : R)
    (h : ∀ x : EuclideanSpace ℂ I,
      2 * ‖C.toEuclideanLin x‖ ^ 2 ≤ ‖(B r).toEuclideanLin x‖ ^ 2) :
    (2 : ℂ) • (Cᴴ * C) ≤ ∑ j, (B j)ᴴ * B j := by
  classical
  apply Matrix.le_iff.mpr
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), add_sub_assoc]
  exact (Matrix.posSemidef_sum _ (fun j _ ↦ Matrix.posSemidef_conjTranspose_mul_self (B j))).add
    (matrix_gram_comp_of_vectorwise C (B r) h)

end PEPSProofs.GaugeGrouping
