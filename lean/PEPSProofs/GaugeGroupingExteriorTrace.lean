import PEPSProofs.GaugeGroupingExterior
import Mathlib.LinearAlgebra.Matrix.Bilinear
import QICLean.Algebra.MatrixAux

/-! Closing a Gram boundary with an arbitrary exterior array is positive. -/

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.Frobenius ComplexOrder

namespace PEPSProofs.GaugeGrouping

variable {I P O J : Type*} [Fintype I] [Fintype P] [Fintype O] [Fintype J]

/-- The exterior states are the columns of `F`, including any existing physical records. -/
noncomputable def exteriorGramTrace (F : Matrix I O ℂ) : Matrix I I ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((Matrix.traceLinearMap O ℂ ℂ).comp
      ((mulLeftLinearMap O ℂ Fᴴ).comp (mulRightLinearMap I ℂ F)))
    fun A hA ↦ by
      change 0 ≤ (Fᴴ * (A * F)).trace
      rw [← Matrix.mul_assoc]
      exact ((Matrix.nonneg_iff_posSemidef.mp hA).conjTranspose_mul_mul_same F).trace_nonneg

theorem exteriorGramTrace_gram_re (F : Matrix I O ℂ) (A : Matrix P I ℂ) :
    (exteriorGramTrace F (Aᴴ * A)).re = ‖A * F‖ ^ 2 := by
  change (Fᴴ * ((Aᴴ * A) * F)).trace.re = _
  have he : Fᴴ * ((Aᴴ * A) * F) = (A * F)ᴴ * (A * F) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]

/-- Summing a recorded local Gram over physical labels yields the squared norm of the
closed state with those labels stored in a new register. -/
theorem exteriorGramTrace_sum_gram_re (F : Matrix I O ℂ) (A : J → Matrix P I ℂ) :
    (exteriorGramTrace F (∑ j, (A j)ᴴ * A j)).re = ∑ j, ‖A j * F‖ ^ 2 := by
  rw [map_sum]
  change Complex.reAddGroupHom _ = _
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ exteriorGramTrace_gram_re F (A j)

end PEPSProofs.GaugeGrouping
