import PEPSProofs.ReadoutWishartAlignment
import QICLean.Algebra.MatrixGramUnitary

/-! A rectangular row coisometry sends a standard complex Gaussian vector
to a standard vector on the row register. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem seedEuclidean_real_inner {K : Type*} [Fintype K] (x y : EuclideanSpace ℂ K) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact real_inner_eq_re_inner ℂ _ _

/-- The real Gaussian law on the complex Euclidean register is preserved
under a rectangular row coisometry. -/
theorem seedCoisometry_measurePreserving (M : Matrix I J ℂ) (hM : M * Mᴴ = 1) :
    MeasurePreserving M.toEuclideanLin (stdGaussian (EuclideanSpace ℂ J)) (stdGaussian (EuclideanSpace ℂ I)) := by
  have h_cont : Continuous M.toEuclideanLin := M.toEuclideanLin.continuous_of_finiteDimensional
  refine ⟨h_cont.measurable, ?_⟩
  let L := M.toEuclideanLin
  let R := Mᴴ.toEuclideanLin
  have h_comp (t : EuclideanSpace ℂ I) : L (R t) = t := by
    change (M.toEuclideanLin.comp Mᴴ.toEuclideanLin) t = _
    rw [← Matrix.toLpLin_mul_same, hM, Matrix.toLpLin_one]
    rfl
  have h_inner (x : EuclideanSpace ℂ J) (t : EuclideanSpace ℂ I) : ⟪L x, t⟫_ℝ = ⟪x, R t⟫_ℝ := by
    calc
      _ = (⟪L x, t⟫_ℂ).re := seedEuclidean_real_inner _ _
      _ = (⟪x, R t⟫_ℂ).re := by
        change (⟪M.toEuclideanLin x, t⟫_ℂ).re = (⟪x, Mᴴ.toEuclideanLin t⟫_ℂ).re
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = _ := (seedEuclidean_real_inner _ _).symm
  have h_norm (t : EuclideanSpace ℂ I) : ‖R t‖ = ‖t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← h_inner (R t) t, h_comp]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map h_cont.measurable.aemeasurable (by fun_prop)]
  change (∫ x, Complex.exp ((⟪L x, t⟫_ℝ : ℂ) * Complex.I) ∂stdGaussian (EuclideanSpace ℂ J)) = _
  simp_rw [h_inner]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, h_norm]

end PEPSProofs.ReadoutBorn
