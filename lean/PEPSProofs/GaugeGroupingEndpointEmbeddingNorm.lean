import PEPSProofs.GaugeGroupingEndpointAlgebra
import QICLean.Algebra.MatrixAux

/-! Physical digit embeddings preserve the full Hilbert–Schmidt endpoint response. -/

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.GaugeGrouping

private theorem basisInclusion_transpose_eq_conjTranspose {I O : Type*} [DecidableEq O]
    (E : I ↪ O) : (Matrix.basisInclusion E)ᵀ = (Matrix.basisInclusion E)ᴴ := by
  ext i o
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.basisInclusion,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  split <;> simp_all

/-- Independent left and right basis inclusions preserve the Frobenius norm. -/
theorem frobenius_norm_basisInclusion_sandwich {I J P Q : Type*}
    [Fintype I] [Fintype J] [Fintype P] [Fintype Q]
    [DecidableEq I] [DecidableEq J] [DecidableEq P] [DecidableEq Q]
    (E : I ↪ P) (F : J ↪ Q) (M : Matrix J I ℂ) :
    ‖Matrix.basisInclusion F * M * (Matrix.basisInclusion E)ᵀ‖ = ‖M‖ := by
  let EF := Matrix.basisInclusion F
  let EE := Matrix.basisInclusion E
  have eh : EEᴴ * EE = 1 := Matrix.basisInclusion_isIsometry E
  have fh : EFᴴ * EF = 1 := Matrix.basisInclusion_isIsometry F
  rw [basisInclusion_transpose_eq_conjTranspose]
  change ‖EF * M * EEᴴ‖ = ‖M‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  apply congrArg Complex.re
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc EFᴴ EF (M * EEᴴ), fh, Matrix.one_mul]
  rw [Matrix.trace_mul_comm EE (Mᴴ * (M * EEᴴ))]
  rw [Matrix.mul_assoc Mᴴ (M * EEᴴ) EE, Matrix.mul_assoc M EEᴴ EE, eh, Matrix.mul_one]

/-- Relabeling either side of a rectangular matrix preserves its Frobenius norm. -/
theorem frobenius_norm_reindex_eq {I J P Q : Type*} [Fintype I] [Fintype J] [Fintype P] [Fintype Q]
    (E : I ≃ P) (F : J ≃ Q) (M : Matrix I J ℂ) :
    ‖Matrix.reindex E F M‖ = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply]
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← F.sum_comp]
  simp only [Equiv.symm_apply_apply]

end PEPSProofs.GaugeGrouping
