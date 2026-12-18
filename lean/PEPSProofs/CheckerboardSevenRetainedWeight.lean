import PEPSProofs.CheckerboardSevenRetainedMixture

/-! The cost carried by an unnormalized positive block, including trace zero. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D : ℕ}

theorem output_scale (U : Rotation D) (ρ : State D) (a : ℝ) :
    output U (a • ρ) = a • output U ρ := by
  unfold output
  rw [Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [partialTraceLeft_apply, Matrix.smul_apply, Finset.smul_sum]

theorem ConvexTest.scale {f : Bond D → ℝ≥0∞} (hf : ConvexTest f)
    {a : ℝ} (ha : 0 ≤ a) : ConvexTest (fun M ↦ f (a • M)) := by
  intro w X hw hs hX
  dsimp only
  rw [Finset.smul_sum]
  simp_rw [smul_comm a]
  exact hf w (fun i ↦ a • X i) hw hs
    fun i ↦ (smul_nonneg ha (hX i).nonneg).posSemidef

theorem ConvexTest.weight {f : Bond D → ℝ≥0∞} (hf : ConvexTest f)
    (c : ℝ≥0∞) : ConvexTest (fun M ↦ c * f M) := by
  intro w X hw hs hX
  refine (mul_le_mul_right (hf w X hw hs hX) c).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem normalized_state {ρ : State D} (hρ : ρ.PosSemidef) (h0 : ρ ≠ 0) :
    (traceNormalized ρ).PosSemidef ∧ (traceNormalized ρ).trace = 1 ∧
      ρ.trace.re • traceNormalized ρ = ρ := by
  obtain ⟨hn, hi⟩ := Complex.nonneg_iff.mp hρ.trace_nonneg
  have hp : ρ.trace.re ≠ 0 := fun hz ↦ h0
    (hρ.trace_eq_zero_iff.mp (Complex.ext hz hi.symm))
  unfold traceNormalized
  refine ⟨(smul_nonneg (inv_nonneg.mpr hn) hρ.nonneg).posSemidef, ?_, ?_⟩
  · rw [Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv]
    conv_rhs => rw [← inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp)]
    exact congrArg _ (Complex.ext rfl hi.symm)
  · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- The scalar trace stays on the original sample. The Gaussian in
the new virtual marginal is fresh, including for a singular block. -/
theorem haar_weighted {ρ : State D} (hρ : ρ.PosSemidef)
    {f : Bond D → ℝ≥0∞} (hf : Measurable f) (hc : ConvexTest f) :
    (∫⁻ U, f (output U ρ) ∂unitaryHaar (Leg D)) ≤
      ∫⁻ y, f (ρ.trace.re • donorDensity y) ∂law (Leg D) := by
  by_cases hz : ρ = 0
  · subst ρ
    have he (U : Rotation D) : output U 0 = 0 := by
      ext i j
      simp [output]
    simp [he]
  obtain ⟨hN, ht, hEq⟩ := normalized_state hρ hz
  have hM : Measurable (fun M : Bond D ↦ f (ρ.trace.re • M)) :=
    hf.comp (show Measurable (fun M : Bond D ↦ ρ.trace.re • M) by fun_prop)
  refine le_trans (le_of_eq ?_) (haar_mixture hN ht hM
    (hc.scale (Complex.nonneg_iff.mp hρ.trace_nonneg).1))
  exact lintegral_congr fun U ↦ by rw [← output_scale, hEq]

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
