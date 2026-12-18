import PEPSProofs.ReadoutSeedCovariance
import PEPSProofs.ReadoutSeedJensen

/-! Conditional Gaussian covariance mixtures obey the inverse fourth moment
comparison, even if individual covariances are rank deficient. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

private def seedGaussianEnergy {L : Type*} [Fintype L] [DecidableEq L]
    (M : Matrix I L ℂ) : ℝ≥0∞ :=
  ∫⁻ g, seedInverseFourth (‖M.toEuclideanLin g‖ ^ 2) ∂stdGaussian (EuclideanSpace ℂ L)

private theorem seedGaussianEnergy_eq_sqrt {L : Type*} [Fintype L] [DecidableEq L]
    (M : Matrix I L ℂ) :
    seedGaussianEnergy M =
      ∫⁻ g, seedInverseFourth ⟪(M * Mᴴ).toEuclideanLin g, g⟫_ℝ ∂stdGaussian (EuclideanSpace ℂ I) := by
  let G := M * Mᴴ
  let S := CFC.sqrt G
  have hHerm : S.IsHermitian := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hSquare : S * Sᴴ = G := by
    rw [hHerm.eq]
    simpa only [S, pow_two] using CFC.sq_sqrt G (Matrix.posSemidef_self_mul_conjTranspose M).nonneg
  have hmap := seedGaussian_map_eq_of_gram_eq M S hSquare.symm
  have hMeas : Measurable (fun x : EuclideanSpace ℂ I ↦ seedInverseFourth (‖x‖ ^ 2)) :=
    seedInverseFourth_measurable.comp (continuous_norm.pow 2).measurable
  unfold seedGaussianEnergy
  rw [← lintegral_map hMeas M.toEuclideanLin.continuous_of_finiteDimensional.measurable,
    hmap, lintegral_map hMeas S.toEuclideanLin.continuous_of_finiteDimensional.measurable]
  refine lintegral_congr fun g ↦ congrArg seedInverseFourth ?_
  rw [← hHerm.eq, seedCovariance_energy, hSquare]

theorem seedGaussian_inverse_fourth_covariance_jensen
    (M : Matrix I J ℂ) (N : A → Matrix I K ℂ) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (hGram : M * Mᴴ = ∑ a, (w a : ℂ) • (N a * (N a)ᴴ)) :
    (∫⁻ g, seedInverseFourth (‖M.toEuclideanLin g‖ ^ 2) ∂stdGaussian (EuclideanSpace ℂ J)) ≤
      ∑ a, ENNReal.ofReal (w a) *
        ∫⁻ g, seedInverseFourth (‖(N a).toEuclideanLin g‖ ^ 2) ∂stdGaussian (EuclideanSpace ℂ K) := by
  change seedGaussianEnergy M ≤ ∑ a, ENNReal.ofReal (w a) * seedGaussianEnergy (N a)
  simp_rw [seedGaussianEnergy_eq_sqrt]
  let f (a : A) (g : EuclideanSpace ℂ I) := ⟪(N a * (N a)ᴴ).toEuclideanLin g, g⟫_ℝ
  have hf (a : A) : Measurable (fun g ↦ seedInverseFourth (f a g)) := by
    apply seedInverseFourth_measurable.comp
    exact ((N a * (N a)ᴴ).toEuclideanLin.continuous_of_finiteDimensional.inner continuous_id).measurable
  change _ ≤ ∑ a, ENNReal.ofReal (w a) * ∫⁻ g, seedInverseFourth (f a g) ∂stdGaussian (EuclideanSpace ℂ I)
  simp_rw [← lintegral_const_mul _ (hf _)]
  rw [← lintegral_finsetSum (f := fun a g ↦ ENNReal.ofReal (w a) * seedInverseFourth (f a g))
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
  change seedInverseFourth ⟪(M * Mᴴ).toEuclideanLin g, g⟫_ℝ ≤ _
  rw [hEq]
  exact seedInverseFourth_finset_jensen w (fun a ↦ f a g) hw hs (fun a ↦ by
    rw [show f a g = ‖(N a)ᴴ.toEuclideanLin g‖ ^ 2 from (seedCovariance_energy (N a) g).symm]
    positivity)

end PEPSProofs.ReadoutBorn
