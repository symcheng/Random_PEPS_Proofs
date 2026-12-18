import PEPSProofs.CheckerboardSevenRetainedWeight

/-! Jointly invariant side data may be kept when a fresh donor is introduced. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {ρ : Ω → State D} {F : Ω → Bond D → ℝ≥0∞}

theorem measurable_evaluation (hρ : Measurable ρ) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x ↦ F x (partialTraceLeft (ρ x))) :=
  hF.comp (measurable_id.prodMk (continuous_partial.measurable.comp hρ))

theorem measurable_rotated (hρ : Measurable ρ) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : Rotation D × Ω ↦ F z.2 (output z.1 (ρ z.2))) := by
  let _ : SecondCountableTopology (State D) :=
    inferInstanceAs (SecondCountableTopology (Leg D → Leg D → ℂ))
  exact hF.comp (measurable_snd.prodMk
    (continuous_output.measurable.comp (measurable_fst.prodMk (hρ.comp measurable_snd))))

omit [SFinite μ] in
theorem rotated_eq (hρ : Measurable ρ) (hF : Measurable (Function.uncurry F))
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {U : Rotation D}
    (hcov : ∀ᵐ x ∂μ, ρ (T x) = U.valᴴ * ρ x * U.val)
    (hfix : ∀ᵐ x ∂μ, F (T x) = F x) :
    (∫⁻ x, F x (output U (ρ x)) ∂μ) =
      ∫⁻ x, F x (partialTraceLeft (ρ x)) ∂μ := by
  refine Eq.trans ?_ (hT.lintegral_comp (measurable_evaluation hρ hF))
  apply lintegral_congr_ae
  filter_upwards [hcov, hfix] with x hx he
  rw [hx, he]
  rfl

/-- No measurable choice of rotations or spectral frames is needed.
For each fixed rotation, it suffices to preserve the original law
and all the side data used by the continuation. -/
theorem transfer (hρ : Measurable ρ) (hp : ∀ᵐ x ∂μ, (ρ x).PosSemidef)
    (hF : Measurable (Function.uncurry F)) (hc : ∀ᵐ x ∂μ, ConvexTest (F x))
    (T : Rotation D → Ω → Ω) (hT : ∀ U, MeasurePreserving (T U) μ μ)
    (hcov : ∀ U, ∀ᵐ x ∂μ, ρ (T U x) = U.valᴴ * ρ x * U.val)
    (hfix : ∀ U, ∀ᵐ x ∂μ, F (T U x) = F x) :
    (∫⁻ x, F x (partialTraceLeft (ρ x)) ∂μ) ≤
      ∫⁻ x, ∫⁻ y, F x ((ρ x).trace.re • donorDensity y) ∂law (Leg D) ∂μ := by
  calc
    _ = ∫⁻ U, ∫⁻ x, F x (output U (ρ x)) ∂μ ∂unitaryHaar (Leg D) := by
      have he (U : Rotation D) := rotated_eq hρ hF (hT U) (hcov U) (hfix U)
      simp only [he, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ U, F x (output U (ρ x)) ∂unitaryHaar (Leg D) ∂μ :=
      lintegral_lintegral_swap (measurable_rotated hρ hF).aemeasurable
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hp, hc] with x hx hcx
      exact haar_weighted hx (hF.comp (measurable_const.prodMk measurable_id)) hcx

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
