import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The real-coordinate small-ball estimate for `app:separatortubes`. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory ProbabilityTheory

/-- Each interval lies in `[-3,3]`, where the density is at least its value at 3. -/
theorem gaussianReal_closedBall_lower {a δ : ℝ} (ha : |a| ≤ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (2 * gaussianPDFReal 0 1 3) * δ ≤ (gaussianReal 0 1).real (Metric.closedBall a δ) := by
  have hdensity : ∀ x ∈ Metric.closedBall a δ, gaussianPDFReal 0 1 3 ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hx₃ : dist x 0 ≤ (3 : ℝ) := calc
      dist x 0 ≤ dist x a + dist a 0 := dist_triangle x a 0
      _ ≤ 1 + 2 := add_le_add ((Metric.mem_closedBall.mp hx).trans hδ₁)
        (by simpa [Real.dist_eq] using ha)
      _ = 3 := by norm_num
    have hsq : x ^ 2 ≤ (3 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa [Real.dist_eq] using hx₃)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by norm_num))
  have h := setIntegral_ge_of_const_le_real measurableSet_closedBall
    measure_closedBall_lt_top.ne hdensity (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_closedBall hδ.le] at h
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rwa [mul_comm 2, mul_assoc]

/-- A common lower bound in every dimension, including the 64 coordinates of a site. -/
theorem stdGaussian_cube_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [Fintype ι] (a : ι → ℝ), (∀ i, |a i| ≤ 2) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (c * δ) ^ Fintype.card ι ≤
          (stdGaussian (EuclideanSpace ℝ ι)).real {x | ∀ i, |x i - a i| ≤ δ} := by
  have hc : 0 < 2 * gaussianPDFReal 0 1 3 :=
    mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  refine ⟨_, hc, ?_⟩
  intro ι _ a ha δ hδ hδ₁
  have hcube : (MeasurableEquiv.toLp 2 (ι → ℝ)) ⁻¹'
      {x : EuclideanSpace ℝ ι | ∀ i, |x i - a i| ≤ δ} =
      Set.univ.pi (fun i ↦ Metric.closedBall (a i) δ) := by
    ext x
    simp [Set.mem_pi, Metric.mem_closedBall, Real.dist_eq]
  rw [measureReal_def, ← map_pi_eq_stdGaussian, ← MeasurableEquiv.coe_toLp,
    MeasurableEquiv.map_apply, hcube, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ (mul_pos hc hδ).le)
  intro i _
  exact gaussianReal_closedBall_lower (ha i) hδ hδ₁

end PEPSProofs.SignedLocalProduct
