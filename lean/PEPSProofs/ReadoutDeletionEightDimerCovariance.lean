import PEPSProofs.ReadoutDeletionEightDimerJensen
import PEPSProofs.ReadoutSeedCovariance

/-! Gaussian covariance Jensen for real inverse powers. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- A nonnegative measurable test of the squared Gaussian output can
be evaluated on the quadratic form of the covariance. -/
theorem readoutGaussian_energy_eq_covariance
    (M : Matrix I J ℂ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ g, F (‖M.toEuclideanLin g‖ ^ 2) ∂stdGaussian (EuclideanSpace ℂ J)) =
      ∫⁻ g, F ⟪(M * Mᴴ).toEuclideanLin g, g⟫_ℝ ∂stdGaussian (EuclideanSpace ℂ I) := by
  let G := M * Mᴴ
  let S := CFC.sqrt G
  have hHerm : S.IsHermitian := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hSquare : S * Sᴴ = G := by
    rw [hHerm.eq]
    simpa only [S, pow_two] using CFC.sq_sqrt G (Matrix.posSemidef_self_mul_conjTranspose M).nonneg
  have hmap := seedGaussian_map_eq_of_gram_eq M S hSquare.symm
  have hm : Measurable (fun x : EuclideanSpace ℂ I ↦ F (‖x‖ ^ 2)) :=
    hF.comp (continuous_norm.pow 2).measurable
  rw [← lintegral_map hm M.toEuclideanLin.continuous_of_finiteDimensional.measurable,
    hmap, lintegral_map hm S.toEuclideanLin.continuous_of_finiteDimensional.measurable]
  refine lintegral_congr fun g ↦ congrArg F ?_
  rw [← hHerm.eq, seedCovariance_energy, hSquare]

/-- The inverse Gaussian energy moment is convex in its covariance
for each real exponent at least one. -/
theorem readoutGaussian_inverse_covariance_jensen {r : ℝ} (hr : 1 ≤ r)
    (M : Matrix I J ℂ) (N : A → Matrix I K ℂ) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (hGram : M * Mᴴ = ∑ a, (w a : ℂ) • (N a * (N a)ᴴ)) :
    (∫⁻ g, readoutInverseEnergy r (‖M.toEuclideanLin g‖ ^ 2) ∂stdGaussian (EuclideanSpace ℂ J)) ≤
      ∑ a, ENNReal.ofReal (w a) *
        ∫⁻ g, readoutInverseEnergy r (‖(N a).toEuclideanLin g‖ ^ 2) ∂stdGaussian (EuclideanSpace ℂ K) := by
  simp_rw [readoutGaussian_energy_eq_covariance _ (measurable_readoutInverseEnergy r)]
  let f (a : A) (g : EuclideanSpace ℂ I) := ⟪(N a * (N a)ᴴ).toEuclideanLin g, g⟫_ℝ
  have hf (a : A) : Measurable (fun g ↦ readoutInverseEnergy r (f a g)) :=
    (measurable_readoutInverseEnergy r).comp
      (((N a * (N a)ᴴ).toEuclideanLin.continuous_of_finiteDimensional.inner continuous_id).measurable)
  change _ ≤ ∑ a, ENNReal.ofReal (w a) * ∫⁻ g, readoutInverseEnergy r (f a g) ∂stdGaussian (EuclideanSpace ℂ I)
  simp_rw [← lintegral_const_mul _ (hf _)]
  rw [← lintegral_finsetSum (f := fun a g ↦ ENNReal.ofReal (w a) * readoutInverseEnergy r (f a g))
    Finset.univ (fun a _ ↦ measurable_const.mul (hf a))]
  apply lintegral_mono
  intro g
  have hEq : ⟪(M * Mᴴ).toEuclideanLin g, g⟫_ℝ = ∑ a, w a * f a g := by
    rw [hGram]
    simp only [Matrix.toEuclideanLin, map_sum, LinearMap.sum_apply, sum_inner]
    apply Finset.sum_congr rfl
    intro a _
    simp only [f, Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply,
      seedEuclidean_real_inner_eq, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  change readoutInverseEnergy r ⟪(M * Mᴴ).toEuclideanLin g, g⟫_ℝ ≤ _
  rw [hEq]
  exact readoutInverseEnergy_finset_jensen hr w (fun a ↦ f a g) hw hs (fun a ↦ by
    rw [show f a g = ‖(N a)ᴴ.toEuclideanLin g‖ ^ 2 from (seedCovariance_energy (N a) g).symm]
    positivity)

end PEPSProofs.ReadoutBorn
