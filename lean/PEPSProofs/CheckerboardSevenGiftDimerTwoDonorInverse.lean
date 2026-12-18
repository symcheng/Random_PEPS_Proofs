import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorBoundsQ
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorLaw
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorReindex

/-! Removing the second donor by conditional convexity costs the ratio
of two recipient radial factors. The remaining angle is the existing
one-donor dimer angle. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem inverseRadial_lintegral {I : Type*} [Fintype I] {a q p : ℕ}
    (hShape : a * Fintype.card I = q) (hp : p < q) :
    (∫⁻ z : Sample (Fin a × I), ENNReal.ofReal (gaussianWishartRadial z ^ (-(p : ℝ)))
      ∂law (Fin a × I)) = ENNReal.ofReal (integerInverseRadial q p) := by
  have hp' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hp
  have hShapePos : 0 < a * Fintype.card I := by omega
  have hs : (0 : ℝ) < ((a * Fintype.card I : ℕ) : ℝ) + -(p : ℝ) := by rw [hShape]; linarith
  rw [gaussianWishartRadial_rpow_lintegral hShapePos hs]
  simp only [integerInverseRadial, hShape, sub_eq_add_neg, neg_neg, Real.rpow_natCast]

/-- For fixed trace-one retained and donated covariances, removing the
second donor bounds the raw Gaussian negative moment. After separating
the radii this is a comparison of the corresponding angular moments. -/
theorem twoDonorRecipient_inverse_drop_le {p : ℕ} (hp : p < 98)
    (τ : Matrix (Fin 7) (Fin 7) ℂ) (B C : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : τ.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hτ₁ : τ.trace = 1) (hB₁ : B.trace = 1) (hC₁ : C.trace = 1) :
    ENNReal.ofReal (integerInverseRadial 196 p) *
      (∫⁻ z : Sample (Fin 7 × (Fin 7 × (Fin 2 × Fin 2))),
        ENNReal.ofReal (recipientAngle (τ ⊗ₖ (B ⊗ₖ C)) z ^ (-(p : ℝ))) ∂law (Fin 7 × (Fin 7 × (Fin 2 × Fin 2)))) ≤
    ENNReal.ofReal (integerInverseRadial 98 p) *
      (∫⁻ z : Sample (Fin 7 × (Fin 7 × Fin 2)),
        ENNReal.ofReal (recipientAngle (τ ⊗ₖ B) z ^ (-(p : ℝ))) ∂law (Fin 7 × (Fin 7 × Fin 2))) := by
  let e₁ : Fin 7 × Fin 2 ≃ Fin 14 := finProdFinEquiv
  let e₂ : Fin 7 × (Fin 2 × Fin 2) ≃ Fin 14 × Fin 2 :=
    (Equiv.prodAssoc (Fin 7) (Fin 2) (Fin 2)).symm.trans (e₁.prodCongr (Equiv.refl _))
  let A := (τ ⊗ₖ B).submatrix e₁.symm e₁.symm
  have hA : A.PosSemidef := (Matrix.posSemidef_submatrix_equiv e₁.symm).mpr (hτ.kronecker hB)
  have hA₁ : A.trace = 1 := by
    have hTrace : A.trace = (τ ⊗ₖ B).trace := e₁.symm.sum_comp (fun i ↦ (τ ⊗ₖ B) i i)
    rw [hTrace, Matrix.trace_kronecker, hτ₁, hB₁, one_mul]
  have hCov : (τ ⊗ₖ (B ⊗ₖ C)).submatrix e₂.symm e₂.symm = A ⊗ₖ C := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change τ (e₁.symm i).1 (e₁.symm k).1 * (B (e₁.symm i).2 (e₁.symm k).2 * C j l) =
      (τ (e₁.symm i).1 (e₁.symm k).1 * B (e₁.symm i).2 (e₁.symm k).2) * C j l
    exact (mul_assoc _ _ _).symm
  let f (t : ℝ) := ENNReal.ofReal (t ^ (-(p : ℝ)))
  have hf : Measurable f := (measurable_id'.pow_const _).ennreal_ofReal
  change ENNReal.ofReal (integerInverseRadial 196 p) *
      (∫⁻ z, f (recipientAngle (τ ⊗ₖ (B ⊗ₖ C)) z) ∂law (Fin 7 × (Fin 7 × (Fin 2 × Fin 2)))) ≤
    ENNReal.ofReal (integerInverseRadial 98 p) *
      (∫⁻ z, f (recipientAngle (τ ⊗ₖ B) z) ∂law (Fin 7 × (Fin 7 × Fin 2)))
  rw [recipientAngle_reindex_lintegral e₂ _ f hf, hCov, recipientAngle_reindex_lintegral e₁ _ f hf]
  have hJ := gaussianProbeTrace_kronecker_inverse_lintegral_le (by decide : 0 < 7)
    A hA hA₁ C hC hC₁ p
  rw [recipientProbe_radial_angle_lintegral (by decide) _ (hA.kronecker hC),
    recipientProbe_radial_angle_lintegral (by decide) _ hA,
    inverseRadial_lintegral (I := Fin 14 × Fin 2) (a := 7) (by decide : 7 * Fintype.card (Fin 14 × Fin 2) = 196)
      (by omega : p < 196),
    inverseRadial_lintegral (I := Fin 14) (a := 7) (by decide : 7 * Fintype.card (Fin 14) = 98) hp] at hJ
  exact hJ

#print axioms twoDonorRecipient_inverse_drop_le

set_option maxHeartbeats 600000 in
private theorem twoDonorDimer_inverse_compare_mul {b p : ℕ} (hb : 0 < b) (hp : p < 98) :
    ENNReal.ofReal (integerInverseRadial 196 p) *
      (∫⁻ z : TwoDonorDimerDraw 7 b, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ (-(p : ℝ)))
        ∂twoDonorDimerLaw 7 b) ≤
    ENNReal.ofReal (integerInverseRadial 98 p) *
      (∫⁻ z : DimerSpectralSample 7 7 b 2 7, ENNReal.ofReal (dimerSpectralAngle z ^ (-(p : ℝ)))
        ∂dimerSpectralLaw 7 7 b 2 7) := by
  let μW := law (Fin b × Fin 7)
  let μD := law (Fin 7 × Fin 2)
  let μU₂ := law (Fin 7 × (Fin 7 × (Fin 2 × Fin 2)))
  let μU₁ := law (Fin 7 × (Fin 7 × Fin 2))
  let A₂ (z : TwoDonorDimerDraw 7 b) := ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ (-(p : ℝ)))
  let A₁ (z : DimerSpectralSample 7 7 b 2 7) := ENNReal.ofReal (dimerSpectralAngle z ^ (-(p : ℝ)))
  let u₂ (y : TwoDonorCovarianceDraw b) := ∫⁻ x, A₂ (y, x) ∂μU₂
  let u₁ (y : TwoDonorWhite b × TwoDonorCompressed) := ∫⁻ x, A₁ (y, x) ∂μU₁
  let R₂ := ENNReal.ofReal (integerInverseRadial 196 p)
  let R₁ := ENNReal.ofReal (integerInverseRadial 98 p)
  let E (y : TwoDonorCovarianceDraw b) := (y.1, y.2.1)
  have hE : MeasurePreserving E (twoDonorCovarianceLaw b) (μW.prod μD) :=
    (MeasurePreserving.id _).prod (measurePreserving_fst (μ := μD) (ν := μD))
  have hA₂ : Measurable A₂ := (measurable_twoDonorDimerSpectralAngle.pow_const _).ennreal_ofReal
  have hA₁ : Measurable A₁ := (measurable_dimerSpectralAngle.pow_const _).ennreal_ofReal
  have hu₂ : Measurable u₂ := hA₂.lintegral_prod_right'
  have hu₁ : Measurable u₁ := hA₁.lintegral_prod_right'
  have hAE : ∀ᵐ y ∂twoDonorCovarianceLaw b, R₂ * u₂ y ≤ R₁ * u₁ (E y) := by
    have hW := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7) hb
    have hD := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 7)
    have hBoth : ∀ᵐ y : TwoDonorCompressed × TwoDonorCompressed ∂μD.prod μD,
        0 < (gaussianProbeMatrix y.1).trace.re ∧ 0 < (gaussianProbeMatrix y.2).trace.re := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hD, Measure.quasiMeasurePreserving_snd.ae hD]
        with y h₁ h₂
      exact ⟨h₁, h₂⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW, Measure.quasiMeasurePreserving_snd.ae hBoth]
      with y hyW hyD
    exact twoDonorRecipient_inverse_drop_le hp
      (normalizedGaussianWishart y.1) (normalizedGaussianWishart y.2.1) (normalizedGaussianWishart y.2.2)
      (normalizedGaussianWishart_posSemidef y.1)
      (normalizedGaussianWishart_posSemidef y.2.1)
      (normalizedGaussianWishart_posSemidef y.2.2)
      (normalizedGaussianWishart_trace y.1 hyW)
      (normalizedGaussianWishart_trace y.2.1 hyD.1)
      (normalizedGaussianWishart_trace y.2.2 hyD.2)
  change R₂ * (∫⁻ z, A₂ z ∂twoDonorDimerLaw 7 b) ≤ R₁ * (∫⁻ z, A₁ z ∂dimerSpectralLaw 7 7 b 2 7)
  rw [lintegral_prod A₂ hA₂.aemeasurable, lintegral_prod A₁ hA₁.aemeasurable]
  change R₂ * (∫⁻ y, u₂ y ∂twoDonorCovarianceLaw b) ≤ R₁ * (∫⁻ y, u₁ y ∂μW.prod μD)
  rw [← lintegral_const_mul R₂ hu₂, ← lintegral_const_mul R₁ hu₁]
  exact (lintegral_mono_ae hAE).trans_eq (hE.lintegral_comp (measurable_const.mul hu₁))

private theorem integerInverseRadial_cast {q p : ℕ} (hp : p < q) :
    integerInverseRadial q p = (integerInverseRadialQ q p : ℝ) := by
  have hG := wishartGammaRatio_eq_ascFactorial (p := q - p) (D := 1)
    (by simp only [Nat.mul_one]; omega) p
  simp only [wishartGammaRatio, Nat.mul_one] at hG
  rw [← Nat.cast_add, Nat.sub_add_cancel hp.le, Nat.cast_sub hp.le] at hG
  unfold integerInverseRadial integerInverseRadialQ
  push_cast
  rw [← hG, div_eq_mul_inv ((q : ℝ) ^ p), inv_div]

private theorem integerInverseRadial_positive {q p : ℕ} (hp : p < q) :
    0 < integerInverseRadial q p := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hpq : (p : ℝ) < q := by exact_mod_cast hp
  exact mul_pos (pow_pos hq _) (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hpq)) (Real.Gamma_pos_of_pos hq))

/-- The two-donor angular inverse moment is bounded by the existing
one-donor beta comparison and an exact ratio of Gaussian radial moments. -/
theorem twoDonorDimerSevenRow_inverse_nat_lintegral_le {b p : ℕ} (hb : p < b) (hp : p < 49) :
    (∫⁻ z : TwoDonorDimerDraw 7 b, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ (-(p : ℝ))) ∂twoDonorDimerLaw 7 b) ≤
      ENNReal.ofReal (twoDonorDimerSevenRowInverseQ b p : ℝ) := by
  have hB := sevenRowDimerAngle_inverse_nat_le hb hp
  have hNN : ∀ᵐ z : DimerSpectralSample 7 7 b 2 7 ∂dimerSpectralLaw 7 7 b 2 7,
      0 ≤ (dimerSpectralAngle z ^ p)⁻¹ :=
    (sevenRowDimerAngle_pos_ae (Nat.zero_lt_of_lt hb)).mono fun _ hz ↦ inv_nonneg.mpr (pow_nonneg hz.le _)
  have hBound₁ :
      (∫⁻ z : DimerSpectralSample 7 7 b 2 7, ENNReal.ofReal (dimerSpectralAngle z ^ (-(p : ℝ)))
        ∂dimerSpectralLaw 7 7 b 2 7) ≤ ENNReal.ofReal (sevenRowDimerInverseQ b p : ℝ) := by
    simp only [Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal hB.1 hNN]
    exact ENNReal.ofReal_le_ofReal hB.2
  have h98 : p < 98 := by omega
  have h196 : p < 196 := by omega
  have hR₂ := integerInverseRadial_positive h196
  have hR₁ := integerInverseRadial_positive h98
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hR₂) ENNReal.ofReal_ne_top).mp
  refine (twoDonorDimer_inverse_compare_mul (Nat.zero_lt_of_lt hb) h98).trans
    ((mul_le_mul' le_rfl hBound₁).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hR₁.le, ← ENNReal.ofReal_mul hR₂.le]
  apply congrArg ENNReal.ofReal
  unfold twoDonorDimerSevenRowInverseQ
  push_cast
  rw [← integerInverseRadial_cast h98, ← integerInverseRadial_cast h196]
  field_simp [hR₂.ne']

#print axioms twoDonorDimerSevenRow_inverse_nat_lintegral_le

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
