import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorNative

/-! The original independent Gaussian tensors of a two-donor dimer and
their compressed angular law. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

abbrev TwoDonorWhite (b : ℕ) := Sample (Fin b × Fin 7)
abbrev TwoDonorCompressed := Sample (Fin 7 × Fin 2)

abbrev TwoDonorCovarianceDraw (b : ℕ) :=
  TwoDonorWhite b × (TwoDonorCompressed × TwoDonorCompressed)

abbrev twoDonorCovarianceLaw (b : ℕ) : Measure (TwoDonorCovarianceDraw b) :=
  (law (Fin b × Fin 7)).prod ((law (Fin 7 × Fin 2)).prod (law (Fin 7 × Fin 2)))

abbrev TwoDonorDimerDraw (a b : ℕ) :=
  TwoDonorCovarianceDraw b × Sample (Fin a × (Fin 7 × (Fin 2 × Fin 2)))

abbrev twoDonorDimerLaw (a b : ℕ) : Measure (TwoDonorDimerDraw a b) :=
  (twoDonorCovarianceLaw b).prod (law (Fin a × (Fin 7 × (Fin 2 × Fin 2))))

abbrev TwoDonorDimerNativeDraw (a b : ℕ) :=
  (TwoDonorWhite b × (Sample (Fin 2 × Fin 7) × Sample (Fin 2 × Fin 7))) ×
    Sample (Fin a × (Fin 7 × (Fin 7 × Fin 7)))

abbrev twoDonorDimerNativeLaw (a b : ℕ) : Measure (TwoDonorDimerNativeDraw a b) :=
  ((law (Fin b × Fin 7)).prod ((law (Fin 2 × Fin 7)).prod (law (Fin 2 × Fin 7)))).prod
    (law (Fin a × (Fin 7 × (Fin 7 × Fin 7))))

/-- The original white radius and the Gaussian probe at the black
endpoint with both actual native donor densities inserted. -/
def twoDonorDimerNativeReadout {a b : ℕ} (z : TwoDonorDimerNativeDraw a b) : ℝ :=
  gaussianWishartRadial z.1.1 *
    gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ (donorDensity z.1.2.1 ⊗ₖ donorDensity z.1.2.2)) z.2

/-- The independent white and donor covariance factors after
compressing each donated leg. -/
def twoDonorDimerSpectralDensity {b : ℕ} (y : TwoDonorCovarianceDraw b) :
    Matrix (Fin 7 × (Fin 2 × Fin 2)) (Fin 7 × (Fin 2 × Fin 2)) ℂ :=
  normalizedGaussianWishart y.1 ⊗ₖ
    (normalizedGaussianWishart y.2.1 ⊗ₖ normalizedGaussianWishart y.2.2)

def twoDonorDimerCompressedReadout {a b : ℕ} (z : TwoDonorDimerDraw a b) : ℝ :=
  gaussianWishartRadial z.1.1 * gaussianProbeTrace (twoDonorDimerSpectralDensity z.1) z.2

def twoDonorDimerSpectralAngle {a b : ℕ} (z : TwoDonorDimerDraw a b) : ℝ :=
  recipientAngle (twoDonorDimerSpectralDensity z.1) z.2

private theorem donorDensity_eq_normalized {D : ℕ} (y : Sample (Fin 2 × Fin D)) :
    donorDensity y = normalizedGaussianWishart y := by
  let M := donorMatrix y * (donorMatrix y)ᴴ
  have h : gaussianProbeMatrix y = ((2 : ℝ)⁻¹) • M := rfl
  unfold donorDensity traceNormalized normalizedGaussianWishart
  rw [h, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_smul, _root_.mul_inv_rev,
    inv_inv, mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]

private theorem measurable_twoDonorProbe {a b K c : ℕ} :
    Measurable (fun z :
        (TwoDonorWhite b × (Sample (Fin c × Fin K) × Sample (Fin c × Fin K))) ×
          Sample (Fin a × (Fin 7 × (Fin K × Fin K))) ↦
      gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ
        (normalizedGaussianWishart z.1.2.1 ⊗ₖ normalizedGaussianWishart z.1.2.2)) z.2) := by
  refine measurable_probeTrace_joint (a := a)
    (A := fun y : TwoDonorWhite b × (Sample (Fin c × Fin K) × Sample (Fin c × Fin K)) ↦
      normalizedGaussianWishart y.1 ⊗ₖ
        (normalizedGaussianWishart y.2.1 ⊗ₖ normalizedGaussianWishart y.2.2)) ?_
  intro i j
  exact ((measurable_dimerNormalized_entry i.1 j.1).comp measurable_fst).mul
    (((measurable_dimerNormalized_entry i.2.1 j.2.1).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_dimerNormalized_entry i.2.2 j.2.2).comp (measurable_snd.comp measurable_snd)))

private theorem measurable_twoDonorWhiteRadius {b : ℕ} :
    Measurable (gaussianWishartRadial : TwoDonorWhite b → ℝ) := by
  change Measurable (fun z : TwoDonorWhite b ↦ gaussianWishartRadial z)
  simp only [gaussianWishartRadial_eq_norm_sq]
  exact (continuous_norm.measurable.pow_const (2 : ℕ)).div_const _

theorem measurable_twoDonorDimerSpectralAngle {a b : ℕ} :
    Measurable (twoDonorDimerSpectralAngle : TwoDonorDimerDraw a b → ℝ) := by
  change Measurable (fun z : TwoDonorDimerDraw a b ↦
    (Fintype.card (Fin 7 × (Fin 2 × Fin 2)) : ℝ) *
      (gaussianProbeTrace (twoDonorDimerSpectralDensity z.1) z.2 / gaussianProbeTrace 1 z.2))
  exact (measurable_twoDonorProbe.div ((measurable_gaussianProbeTrace 1).comp measurable_snd)).const_mul _

theorem twoDonorDimerSpectralDensity_posSemidef {b : ℕ} (y : TwoDonorCovarianceDraw b) :
    (twoDonorDimerSpectralDensity y).PosSemidef :=
  (normalizedGaussianWishart_posSemidef y.1).kronecker
    ((normalizedGaussianWishart_posSemidef y.2.1).kronecker (normalizedGaussianWishart_posSemidef y.2.2))

theorem twoDonorDimerSpectralDensity_trace_one_ae {b : ℕ} (hb : 0 < b) :
    ∀ᵐ y ∂twoDonorCovarianceLaw b, (twoDonorDimerSpectralDensity y).trace = 1 := by
  have hW := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7) hb
  have hB := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 7)
  have hBoth : ∀ᵐ z : TwoDonorCompressed × TwoDonorCompressed
      ∂(law (Fin 7 × Fin 2)).prod (law (Fin 7 × Fin 2)),
        0 < (gaussianProbeMatrix z.1).trace.re ∧ 0 < (gaussianProbeMatrix z.2).trace.re := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB, Measure.quasiMeasurePreserving_snd.ae hB]
      with z h₁ h₂
    exact ⟨h₁, h₂⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW, Measure.quasiMeasurePreserving_snd.ae hBoth]
    with y hyW hyB
  simp only [twoDonorDimerSpectralDensity, Matrix.trace_kronecker, normalizedGaussianWishart_trace y.1 hyW,
    normalizedGaussianWishart_trace y.2.1 hyB.1, normalizedGaussianWishart_trace y.2.2 hyB.2, one_mul]

theorem twoDonorDimerSpectralAngle_pos_ae {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ z : TwoDonorDimerDraw a b ∂twoDonorDimerLaw a b, 0 < twoDonorDimerSpectralAngle z := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_twoDonorDimerSpectralAngle)]
  filter_upwards [twoDonorDimerSpectralDensity_trace_one_ae hb] with y hy
  let A := twoDonorDimerSpectralDensity y
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos ha A (twoDonorDimerSpectralDensity_posSemidef y) hy,
    gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7 × (Fin 2 × Fin 2)) ha] with x hx hTx
  change 0 < recipientAngle A x
  unfold recipientAngle gaussianWishartNormalizedProbe
  have hOne : gaussianProbeTrace (1 : Matrix (Fin 7 × (Fin 2 × Fin 2)) (Fin 7 × (Fin 2 × Fin 2)) ℂ) x =
      (gaussianProbeMatrix x).trace.re := by simp only [gaussianProbeTrace, Matrix.one_mul]
  rw [hOne]
  exact mul_pos (by norm_num [Fintype.card_prod]) (div_pos hx hTx)

theorem measurable_twoDonorDimerCompressedReadout {a b : ℕ} :
    Measurable (twoDonorDimerCompressedReadout : TwoDonorDimerDraw a b → ℝ) :=
  (measurable_twoDonorWhiteRadius.comp (measurable_fst.comp measurable_fst)).mul measurable_twoDonorProbe

theorem twoDonorDimerNative_reduce_lintegral {a b : ℕ} (hb : 0 < b)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : TwoDonorDimerNativeDraw a b, f (twoDonorDimerNativeReadout z) ∂twoDonorDimerNativeLaw a b) =
      ∫⁻ z : TwoDonorDimerDraw a b, f (twoDonorDimerCompressedReadout z) ∂twoDonorDimerLaw a b := by
  let E (y : TwoDonorWhite b × (Sample (Fin 2 × Fin 7) × Sample (Fin 2 × Fin 7))) :=
    (y.1, (oppositeDonorSample 7 y.2.1, oppositeDonorSample 7 y.2.2))
  have hE : MeasurePreserving E
      ((law (Fin b × Fin 7)).prod ((law (Fin 2 × Fin 7)).prod (law (Fin 2 × Fin 7))))
      (twoDonorCovarianceLaw b) :=
    (MeasurePreserving.id _).prod ((oppositeDonorSample_measurePreserving 7).prod
      (oppositeDonorSample_measurePreserving 7))
  have hNm : Measurable (twoDonorDimerNativeReadout : TwoDonorDimerNativeDraw a b → ℝ) := by
    change Measurable (fun z : TwoDonorDimerNativeDraw a b ↦ twoDonorDimerNativeReadout z)
    simp only [twoDonorDimerNativeReadout, donorDensity_eq_normalized]
    exact (measurable_twoDonorWhiteRadius.comp (measurable_fst.comp measurable_fst)).mul measurable_twoDonorProbe
  let N (z : TwoDonorDimerNativeDraw a b) := f (twoDonorDimerNativeReadout z)
  let C (z : TwoDonorDimerDraw a b) := f (twoDonorDimerCompressedReadout z)
  have hN : Measurable N := hf.comp hNm
  have hC : Measurable C := hf.comp measurable_twoDonorDimerCompressedReadout
  change (∫⁻ z, N z ∂twoDonorDimerNativeLaw a b) = ∫⁻ z, C z ∂twoDonorDimerLaw a b
  rw [lintegral_prod N hN.aemeasurable, lintegral_prod C hC.aemeasurable]
  refine (lintegral_congr_ae ?_).trans (hE.lintegral_comp hC.lintegral_prod_right')
  have hWhite := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7) hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hWhite] with y hy
  let g (t : ℝ) := f (gaussianWishartRadial y.1 * t)
  exact nativeDimer_twoDonor_conditional_lintegral (by decide : 2 ≤ 7) a _
    (normalizedGaussianWishart_posSemidef y.1) (normalizedGaussianWishart_trace y.1 hy) y.2.1 y.2.2 g
    (hf.comp (measurable_id'.const_mul _))

#print axioms twoDonorDimerSpectralAngle_pos_ae
#print axioms twoDonorDimerNative_reduce_lintegral

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
