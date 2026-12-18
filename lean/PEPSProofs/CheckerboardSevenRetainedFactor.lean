import PEPSProofs.CheckerboardSevenRetainedBlock

/-! Factorization of the scalar cost and the fresh donor in the upper bound. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {n D : ℕ} {J : Type*} [Fintype J]

theorem measurable_donor : Measurable (donorDensity (D := D)) := by
  simp_rw [show donorDensity (D := D) = marginal ∘ sampleEquiv from
    funext fun x ↦ (marginal_sample x).symm]
  exact measurable_marginal.comp sampleEquiv.continuous.measurable

theorem inverse_mul {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (b : ℝ) :
    readoutInverseEnergy r (a * b) = readoutInverseEnergy r a * readoutInverseEnergy r b := by
  unfold readoutInverseEnergy
  rw [ENNReal.ofReal_mul ha, ENNReal.mul_inv (by simp) (by simp), ENNReal.mul_rpow_of_nonneg _ _ hr]

theorem measurable_energy (E : Bond D →ₗ[ℝ] ℝ) :
    Measurable E :=
  E.continuous_of_finiteDimensional.measurable

theorem donor_scale {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (c : ℝ≥0∞)
    (E : Bond D →ₗ[ℝ] ℝ) :
    (∫⁻ y, c * readoutInverseEnergy r (E (a • donorDensity y)) ∂law (Leg D)) =
      c * readoutInverseEnergy r a *
        ∫⁻ y, readoutInverseEnergy r (E (donorDensity y)) ∂law (Leg D) := by
  have hm : Measurable (fun y ↦ readoutInverseEnergy r (E (donorDensity y))) :=
    (measurable_readoutInverseEnergy r).comp ((measurable_energy E).comp measurable_donor)
  simp_rw [map_smul, smul_eq_mul, inverse_mul hr ha, ← mul_assoc]
  exact lintegral_const_mul _ hm

theorem measurable_radius {C : Bond n → Matrix (Fin n) J ℂ} (hC : Measurable C) :
    Measurable (fun x : Draw D n ↦ (block (C (dataGram x)) x).trace.re) :=
  Complex.continuous_re.measurable.comp
    (continuous_id.matrix_trace.measurable.comp (measurable_block hC))

/-- The scalar cost is left with the original Gram and any measurable
weight on it. The second expectation has neither the weight nor a
conditional law. No nonsingularity or finite-moment assumption is used. -/
theorem factor_inverse {r : ℝ} (hr : 1 ≤ r)
    {C : Bond n → Matrix (Fin n) J ℂ} (hC : Measurable C)
    {w : Bond n → ℝ≥0∞} (hw : Measurable w) (E : Bond D →ₗ[ℝ] ℝ)
    (hE : ∀ M, M.PosSemidef → 0 ≤ E M) :
    (∫⁻ x : Draw D n, w (dataGram x) * readoutInverseEnergy r
      (E (partialTraceLeft (block (C (dataGram x)) x))) ∂law (Fin n × Leg D)) ≤
    (∫⁻ x : Draw D n, w (dataGram x) * readoutInverseEnergy r
      (block (C (dataGram x)) x).trace.re ∂law (Fin n × Leg D)) *
      ∫⁻ y, readoutInverseEnergy r (E (donorDensity y)) ∂law (Leg D) := by
  let F := fun g M ↦ w g * readoutInverseEnergy r (E M)
  have hF : Measurable (Function.uncurry F) :=
    (hw.comp measurable_fst).mul ((measurable_readoutInverseEnergy r).comp
      ((measurable_energy E).comp measurable_snd))
  refine (gaussian_block hC hF fun x ↦ (inverse_convex hr E hE).weight _).trans_eq ?_
  have hm : Measurable (fun x : Draw D n ↦ w (dataGram x) *
      readoutInverseEnergy r (block (C (dataGram x)) x).trace.re) :=
    (hw.comp continuous_dataGram.measurable).mul
      ((measurable_readoutInverseEnergy r).comp (measurable_radius hC))
  rw [← lintegral_mul_const _ hm]
  apply lintegral_congr
  intro x
  exact donor_scale (zero_le_one.trans hr)
    (Complex.nonneg_iff.mp (block_pos _ x).trace_nonneg).1 _ E

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
