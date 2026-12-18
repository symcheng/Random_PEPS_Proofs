import PEPSProofs.CheckerboardSevenTracedEnvelope
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorLaw

/-! Fixed-density comparison for the two recipient spaces in the fully traced dimer. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

theorem beta_six {m : ℕ} (hm : m = 14 ∨ m = 28) :
    (m : ℝ) ^ (-(↑(6 : ℕ) : ℝ)) * (Real.Gamma ((14 : ℕ) - (↑(6 : ℕ) : ℝ)) *
      Real.Gamma (14 * m : ℕ) / (Real.Gamma (14 : ℕ) *
        Real.Gamma ((14 * m : ℕ) - (↑(6 : ℕ) : ℝ)))) ≤ 6 := by
  have h : 6 < 14 * m := by omega
  calc
    _ = integerInverseRadial 14 6 / integerInverseRadial (14*m) 6 := by
      unfold integerInverseRadial
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_eq_mul_inv, mul_inv, inv_inv]
      field_simp
    _ ≤ 6 := by
      rw [integerInverseRadial_eq_cast (by decide : 6 < 14), integerInverseRadial_eq_cast h,
        ← Rat.cast_div]
      exact_mod_cast (show integerInverseRadialQ 14 6 / integerInverseRadialQ (14*m) 6 ≤ 6 by
        rcases hm with rfl | rfl <;> decide +kernel)

variable {I Y : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Y]
  {ν : Measure Y} [IsProbabilityMeasure ν]

theorem conditional_six (hm : Fintype.card I = 14 ∨ Fintype.card I = 28)
    (A : Y → Matrix I I ℂ) (hA : ∀ y, (A y).PosSemidef) (ht : ∀ᵐ y ∂ν, (A y).trace = 1)
    (hX : Measurable (fun z : Y × Sample (Fin 14 × I) ↦ recipientAngle (A z.1) z.2)) :
    (∫⁻ z : Y × Sample (Fin 14 × I), ENNReal.ofReal ((recipientAngle (A z.1) z.2 ^ 6)⁻¹)
      ∂ν.prod (law (Fin 14 × I))) ≤ ENNReal.ofReal 6 := by
  have hi : 1 < Fintype.card I := by omega
  have hg : Measurable (fun z : Y × Sample (Fin 14 × I) ↦ (recipientAngle (A z.1) z.2 ^ 6)⁻¹) :=
    (hX.pow_const (6 : ℕ)).inv
  rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Y, ENNReal.ofReal 6 ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ht] with y hy
      have h := checkerboardSeven_fixedDensity_angular_inverse_le
        (by decide : 6 < 14) hi (A y) (hA y) hy
      rw [← ENNReal.ofReal_mul (by positivity)] at h
      simpa only [recipientAngle, Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast] using
        h.trans (ENNReal.ofReal_le_ofReal (beta_six hm))
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

abbrev OneCov := Sample (Fin 14 × Fin 7) × Sample (Fin 7 × Fin 2)
abbrev oneLaw := (law (Fin 14 × Fin 7)).prod (law (Fin 7 × Fin 2))

def oneDensity (y : OneCov) : Matrix (Fin 7 × Fin 2) (Fin 7 × Fin 2) ℂ :=
  normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2

theorem one_psd (y : OneCov) : (oneDensity y).PosSemidef :=
  (normalizedGaussianWishart_posSemidef y.1).kronecker (normalizedGaussianWishart_posSemidef y.2)

theorem one_trace : ∀ᵐ y ∂oneLaw, (oneDensity y).trace = 1 := by
  have hW := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7) (by decide : 0 < 14)
  have hB := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 7)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW, Measure.quasiMeasurePreserving_snd.ae hB]
    with y hw hb
  rw [oneDensity, Matrix.trace_kronecker, normalizedGaussianWishart_trace y.1 hw,
    normalizedGaussianWishart_trace y.2 hb, one_mul]

theorem one_pos : ∀ᵐ z ∂dimerSpectralLaw 14 7 14 2 7, 0 < dimerSpectralAngle z := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_dimerSpectralAngle)]
  filter_upwards [one_trace] with y hy
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos (by decide : 0 < 14) _ (one_psd y) hy,
    gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7 × Fin 2) (by decide : 0 < 14)] with x hx ht
  change 0 < recipientAngle (oneDensity y) x
  refine mul_pos (by norm_num [Fintype.card_prod]) (div_pos hx ?_)
  simpa only [gaussianProbeTrace, Matrix.one_mul] using ht

theorem one_six :
    (∫⁻ z, ENNReal.ofReal ((dimerSpectralAngle z ^ 6)⁻¹) ∂dimerSpectralLaw 14 7 14 2 7) ≤
      ENNReal.ofReal 6 := by
  exact conditional_six (Or.inl (by decide)) oneDensity one_psd one_trace measurable_dimerSpectralAngle

theorem two_six :
    (∫⁻ z, ENNReal.ofReal ((twoDonorDimerSpectralAngle z ^ 6)⁻¹) ∂twoDonorDimerLaw 14 14) ≤
      ENNReal.ofReal 6 := by
  exact conditional_six (Or.inr (by decide)) twoDonorDimerSpectralDensity
    twoDonorDimerSpectralDensity_posSemidef
    (twoDonorDimerSpectralDensity_trace_one_ae (by decide : 0 < 14))
    measurable_twoDonorDimerSpectralAngle

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
