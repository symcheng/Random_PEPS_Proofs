import PEPSProofs.CheckerboardSevenTracedRows
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientNative
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorLaw

/-! Identify the extended inverse energy with the native donated dimer law.
Only strict positivity almost everywhere is needed for this conversion. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal ComplexOrder Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

variable {K Y : Type*} [Fintype K] [MeasurableSpace Y]
  {a b : ℕ} {ν : Measure Y} {B : Y → Matrix K K ℂ}

omit [MeasurableSpace Y] in
theorem energy_eq (z : Draw K Y a b) (hz : 0 < (gaussianProbeMatrix z.1.1).trace.re) :
    energy B z = gaussianWishartRadial z.1.1 *
      gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ B z.1.2) z.2 := by
  simp only [energy, gaussianWishartRadial, Fintype.card_fin, Nat.cast_ofNat,
    gaussianProbeTrace, normalizedGaussianWishart, Matrix.smul_kronecker, Matrix.smul_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  field_simp

variable [DecidableEq K]

theorem energy_pos (ha : 0 < a) (hb : 0 < b) (hm : ∀ i j, Measurable (fun y ↦ B y i j))
    (hp : ∀ y, (B y).PosSemidef) (ht : ∀ᵐ y ∂ν, (B y).trace = 1) :
    ∀ᵐ z ∂drawLaw K ν a b, 0 < energy B z := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (measurable_energy hm))]
  have hw := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7) hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw, Measure.quasiMeasurePreserving_snd.ae ht]
    with y h₁ h₂
  let A := normalizedGaussianWishart y.1 ⊗ₖ B y.2
  have hA : A.PosSemidef := (normalizedGaussianWishart_posSemidef y.1).kronecker (hp _)
  have hT : A.trace = 1 := by
    simp only [A, Matrix.trace_kronecker, normalizedGaussianWishart_trace y.1 h₁, h₂, one_mul]
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos ha A hA hT] with x hx
  rw [energy_eq (y, x) h₁]
  exact mul_pos (div_pos h₁ (by norm_num)) hx

theorem moment_eq {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ i j, Measurable (fun y ↦ B y i j)) (hp : ∀ y, (B y).PosSemidef)
    (ht : ∀ᵐ y ∂ν, (B y).trace = 1) :
    moment ν B r a b =
      ∫⁻ z, ENNReal.ofReal ((gaussianWishartRadial z.1.1 *
        gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ B z.1.2) z.2) ^ (-r))
        ∂drawLaw K ν a b := by
  have hw : ∀ᵐ y ∂(law (Fin b × Fin 7)).prod ν, 0 < (gaussianProbeMatrix y.1).trace.re :=
    Measure.quasiMeasurePreserving_fst.ae (gaussianProbeMatrix_trace_re_ae_pos hb)
  apply lintegral_congr_ae
  filter_upwards [energy_pos ha hb hm hp ht, Measure.quasiMeasurePreserving_fst.ae hw] with z hz h
  rw [readoutInverseEnergy_of_pos hr hz, energy_eq z h]

abbrev Gift := Sample (Fin 7 × Fin 2)
abbrev giftLaw := law (Fin 7 × Fin 2)
abbrev single (y : Gift) := normalizedGaussianWishart y

theorem gift_trace : ∀ᵐ y ∂giftLaw, (single y).trace = 1 :=
  (gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 7)).mono fun y hy ↦
    normalizedGaussianWishart_trace y hy

def pair (y : Gift × Gift) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  single y.1 ⊗ₖ single y.2

theorem pair_measurable (i j : Fin 2 × Fin 2) : Measurable (fun y ↦ pair y i j) :=
  ((measurable_dimerNormalized_entry i.1 j.1).comp measurable_fst).mul
    ((measurable_dimerNormalized_entry i.2 j.2).comp measurable_snd)

theorem pair_psd (y : Gift × Gift) : (pair y).PosSemidef :=
  (normalizedGaussianWishart_posSemidef y.1).kronecker (normalizedGaussianWishart_posSemidef y.2)

theorem pair_trace : ∀ᵐ y ∂giftLaw.prod giftLaw, (pair y).trace = 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae gift_trace, Measure.quasiMeasurePreserving_snd.ae gift_trace]
    with y h₁ h₂
  rw [pair, Matrix.trace_kronecker, h₁, h₂, one_mul]

theorem one_eq {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ z, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-r)) ∂singleGiftDimerNativeLawWithRows a b) =
      moment giftLaw single r a b := by
  rw [singleGiftDimerNative_reduce_lintegral hb (fun x ↦ ENNReal.ofReal (x ^ (-r)))
    ((measurable_id'.pow_const _).ennreal_ofReal)]
  exact (moment_eq hr ha hb measurable_dimerNormalized_entry normalizedGaussianWishart_posSemidef gift_trace).symm

theorem two_eq {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ z, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-r)) ∂twoDonorDimerNativeLaw a b) =
      moment (giftLaw.prod giftLaw) pair r a b := by
  rw [twoDonorDimerNative_reduce_lintegral hb (fun x ↦ ENNReal.ofReal (x ^ (-r)))
    ((measurable_id'.pow_const _).ennreal_ofReal)]
  exact (moment_eq hr ha hb pair_measurable pair_psd pair_trace).symm

theorem one_mono {a₀ b₀ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha : a₀ ≤ a) (hb : b₀ ≤ b) :
    (∫⁻ z, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-r)) ∂singleGiftDimerNativeLawWithRows a b) ≤
      (∫⁻ z, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-r)) ∂singleGiftDimerNativeLawWithRows a₀ b₀) := by
  rw [one_eq (zero_le_one.trans hr) (ha₀.trans_le ha) (hb₀.trans_le hb),
    one_eq (zero_le_one.trans hr) ha₀ hb₀]
  exact moment_mono measurable_dimerNormalized_entry normalizedGaussianWishart_posSemidef
    hr ha₀ hb₀ ha hb

theorem two_mono {a₀ b₀ : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha : a₀ ≤ a) (hb : b₀ ≤ b) :
    (∫⁻ z, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-r)) ∂twoDonorDimerNativeLaw a b) ≤
      (∫⁻ z, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-r)) ∂twoDonorDimerNativeLaw a₀ b₀) := by
  rw [two_eq (zero_le_one.trans hr) (ha₀.trans_le ha) (hb₀.trans_le hb),
    two_eq (zero_le_one.trans hr) ha₀ hb₀]
  exact moment_mono pair_measurable pair_psd
    hr ha₀ hb₀ ha hb

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
