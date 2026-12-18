import PEPSProofs.ReadoutSeedCoisometry

/-! Gaussian output laws are determined by their row Gram matrices, including
when the covariance is singular. This permits a common standard Gaussian for
the Schmidt terms of a conditional seed. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem seedEuclidean_real_inner_eq {K : Type*} [Fintype K]
    (x y : EuclideanSpace ℂ K) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_eq_re_inner ℂ _ _

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

private theorem seedCovariance_inner (M : Matrix I J ℂ)
    (x : EuclideanSpace ℂ J) (t : EuclideanSpace ℂ I) :
    ⟪M.toEuclideanLin x, t⟫_ℝ = ⟪x, Mᴴ.toEuclideanLin t⟫_ℝ := by
  rw [seedEuclidean_real_inner_eq, seedEuclidean_real_inner_eq,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem seedCovariance_energy (M : Matrix I J ℂ) (t : EuclideanSpace ℂ I) :
    ‖Mᴴ.toEuclideanLin t‖ ^ 2 = ⟪(M * Mᴴ).toEuclideanLin t, t⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← seedCovariance_inner M]
  have h : M.toEuclideanLin (Mᴴ.toEuclideanLin t) = (M * Mᴴ).toEuclideanLin t := by
    change (M.toEuclideanLin.comp Mᴴ.toEuclideanLin) t = _
    rw [← Matrix.toLpLin_mul_same]
  rw [h]

theorem seedGaussian_map_eq_of_gram_eq (M : Matrix I J ℂ) (N : Matrix I K ℂ)
    (h : M * Mᴴ = N * Nᴴ) :
    (stdGaussian (EuclideanSpace ℂ J)).map M.toEuclideanLin =
      (stdGaussian (EuclideanSpace ℂ K)).map N.toEuclideanLin := by
  have hM : Continuous M.toEuclideanLin := M.toEuclideanLin.continuous_of_finiteDimensional
  have hN : Continuous N.toEuclideanLin := N.toEuclideanLin.continuous_of_finiteDimensional
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hM.measurable.aemeasurable (by fun_prop),
    charFun_apply, integral_map hN.measurable.aemeasurable (by fun_prop)]
  change (∫ x, Complex.exp ((⟪M.toEuclideanLin x, t⟫_ℝ : ℂ) * Complex.I) ∂stdGaussian (EuclideanSpace ℂ J)) =
    (∫ y, Complex.exp ((⟪N.toEuclideanLin y, t⟫_ℝ : ℂ) * Complex.I) ∂stdGaussian (EuclideanSpace ℂ K))
  simp_rw [seedCovariance_inner]
  rw [← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]
  have henergy : ‖Mᴴ.toEuclideanLin t‖ ^ 2 = ‖Nᴴ.toEuclideanLin t‖ ^ 2 := by
    rw [seedCovariance_energy, seedCovariance_energy, h]
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp henergy
  rw [hnorm]

end PEPSProofs.ReadoutBorn
