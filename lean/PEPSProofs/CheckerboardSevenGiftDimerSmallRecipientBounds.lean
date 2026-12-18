import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientAngular
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientCutoff
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientNative
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawTable

/-! Analytic bounds for the compressed Gaussian angle of the
singly gifted dimer with seven retained recipient rows. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff radialMajorantQ radialMajorantQ_cast)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper sqrt_le_sqrtUpper)

private abbrev Draw (b : ℕ) := DimerSpectralSample 7 7 b 2 7
private abbrev μ (b : ℕ) := dimerSpectralLaw 7 7 b 2 7

private theorem gamma_nat_ratio_eq_ascFactorial {q p : ℕ} (h : p < q) :
    Real.Gamma q / Real.Gamma ((q : ℝ) - p) = ((q - p).ascFactorial p : ℝ) := by
  have hG := wishartGammaRatio_eq_ascFactorial (p := q - p) (D := 1)
    (by simp only [Nat.mul_one]; omega) p
  simp only [wishartGammaRatio, Nat.mul_one] at hG
  rwa [← Nat.cast_add, Nat.sub_add_cancel h.le, Nat.cast_sub h.le] at hG

theorem integerInverseRadial_eq_cast {q p : ℕ} (h : p < q) :
    integerInverseRadial q p = (integerInverseRadialQ q p : ℝ) := by
  unfold integerInverseRadial integerInverseRadialQ
  push_cast
  rw [← gamma_nat_ratio_eq_ascFactorial h, div_eq_mul_inv ((q : ℝ) ^ p), inv_div]

def sevenRowDimerInverseQ (b p : ℕ) : ℚ :=
  integerInverseRadialQ 49 p / integerInverseRadialQ 98 p *
    ((b * 7 - p).ascFactorial p : ℚ) / ((7 : ℚ) ^ p * ((b - p).ascFactorial p : ℚ))

private theorem integerInverseRadialQ_nonneg (q p : ℕ) : 0 ≤ integerInverseRadialQ q p := by
  unfold integerInverseRadialQ
  positivity

private theorem sevenRowDimerInverseQ_nonneg (b p : ℕ) : 0 ≤ sevenRowDimerInverseQ b p := by
  unfold sevenRowDimerInverseQ
  positivity [integerInverseRadialQ_nonneg 49 p, integerInverseRadialQ_nonneg 98 p]

theorem sevenRowDimerAngle_pos_ae {b : ℕ} (hb : 0 < b) : ∀ᵐ z : Draw b ∂(μ b), 0 < dimerSpectralAngle z := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_dimerSpectralAngle)]
  have hW := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7) hb
  have hB := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 7)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW, Measure.quasiMeasurePreserving_snd.ae hB]
    with y hyW hyB
  let A := normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2
  have hA : A.PosSemidef := (normalizedGaussianWishart_posSemidef y.1).kronecker
    (normalizedGaussianWishart_posSemidef y.2)
  have hAt : A.trace = 1 := by
    simp only [A, Matrix.trace_kronecker, normalizedGaussianWishart_trace y.1 hyW,
      normalizedGaussianWishart_trace y.2 hyB, one_mul]
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos (by decide : 0 < 7) A hA hAt,
    gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7 × Fin 2) (by decide : 0 < 7)] with x hx hTx
  change 0 < recipientAngle A x
  unfold recipientAngle gaussianWishartNormalizedProbe
  have hOne : gaussianProbeTrace (1 : Matrix (Fin 7 × Fin 2) (Fin 7 × Fin 2) ℂ) x =
      (gaussianProbeMatrix x).trace.re := by simp only [gaussianProbeTrace, Matrix.one_mul]
  rw [hOne]
  exact mul_pos (by norm_num [Fintype.card_prod] : 0 < ((Fintype.card (Fin 7 × Fin 2) : ℕ) : ℝ)) (div_pos hx hTx)

/-- The exchanged-end Beta comparison gives a rational upper bound
at every positive white column count and admissible integer order. -/
theorem sevenRowDimerAngle_inverse_nat_le {b p : ℕ} (hb : p < b) (hp : p < 49) :
    Integrable (fun z : Draw b ↦ (dimerSpectralAngle z ^ p)⁻¹) (μ b) ∧
    (∫ z : Draw b, (dimerSpectralAngle z ^ p)⁻¹ ∂(μ b)) ≤ (sevenRowDimerInverseQ b p : ℝ) := by
  let g (z : Draw b) := (dimerSpectralAngle z ^ p)⁻¹
  have hg : Measurable g := (measurable_dimerSpectralAngle.pow_const _).inv
  have hL := dimerSpectralAngle_inverse_exchange_le (a := 7) (D := 7) (b := b) (K := 2)
    (c := 7) (p := p) (by decide) (by decide) (by decide) (by decide) hp hb
  have hQ₀ : 0 ≤ (integerInverseRadialQ 49 p : ℝ) / (integerInverseRadialQ 98 p : ℝ) :=
    div_nonneg (Rat.cast_nonneg.mpr (integerInverseRadialQ_nonneg 49 p))
      (Rat.cast_nonneg.mpr (integerInverseRadialQ_nonneg 98 p))
  have hRad : ENNReal.ofReal (integerInverseRadial (7 * 7) p / integerInverseRadial (7 * (7 * 2)) p) =
      ENNReal.ofReal ((integerInverseRadialQ 49 p : ℝ) / (integerInverseRadialQ 98 p : ℝ)) := by
    rw [integerInverseRadial_eq_cast hp, integerInverseRadial_eq_cast (q := 7 * (7 * 2)) (by omega)]
  have hBig : p < b * 7 := hb.trans_le (Nat.le_mul_of_pos_right b (by decide))
  have hBeta : ENNReal.ofReal (((7 : ℕ) : ℝ) ^ (-(p : ℝ))) *
        ENNReal.ofReal (Real.Gamma ((b : ℝ) - p) * Real.Gamma (b * 7 : ℕ) /
          (Real.Gamma b * Real.Gamma ((b * 7 : ℕ) - (p : ℝ)))) =
      ENNReal.ofReal (((b * 7 - p).ascFactorial p : ℝ) /
        ((7 : ℝ) ^ p * ((b - p).ascFactorial p : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by norm_num)]
    apply congrArg ENNReal.ofReal
    rw [← gamma_nat_ratio_eq_ascFactorial hb, ← gamma_nat_ratio_eq_ascFactorial hBig, Real.rpow_natCast]
    have hb' : (p : ℝ) < b := by exact_mod_cast hb
    have hBig' : (p : ℝ) < ((b * 7 : ℕ) : ℝ) := by exact_mod_cast hBig
    have hb₀ : (0 : ℝ) < b := (Nat.cast_nonneg p).trans_lt hb'
    simp only [Nat.cast_ofNat]
    field_simp [show (7 : ℝ) ^ p ≠ 0 by positivity,
      (Real.Gamma_pos_of_pos (sub_pos.mpr hb')).ne',
      (Real.Gamma_pos_of_pos hb₀).ne',
      (Real.Gamma_pos_of_pos (sub_pos.mpr hBig')).ne']
  have hUpper : (∫⁻ z : Draw b, ENNReal.ofReal (g z) ∂(μ b)) ≤ ENNReal.ofReal (sevenRowDimerInverseQ b p : ℝ) := by
    rw [hRad, hBeta, ← ENNReal.ofReal_mul hQ₀] at hL
    simpa only [g, Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast, sevenRowDimerInverseQ,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, mul_div_assoc] using hL
  have hNN : ∀ᵐ z ∂(μ b), 0 ≤ g z :=
    (sevenRowDimerAngle_pos_ae (Nat.zero_lt_of_lt hb)).mono fun _ hz ↦ inv_nonneg.mpr (pow_nonneg hz.le _)
  have hInt : Integrable g (μ b) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact hUpper.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hg.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (sevenRowDimerInverseQ_nonneg b p))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper

/-- The exchanged-end inverse thirtieth moment for the 686-column dimer. -/
theorem smallRecipientAngle_inverse_thirty :
    Integrable (fun z : Draw 686 ↦ (dimerSpectralAngle z ^ (30 : ℕ))⁻¹) (μ 686) ∧
    (∫ z : Draw 686, (dimerSpectralAngle z ^ (30 : ℕ))⁻¹ ∂(μ 686)) ≤ (smallRecipientInverseThirtyQ : ℝ) :=
  sevenRowDimerAngle_inverse_nat_le (by decide : 30 < 686) (by decide)

#print axioms sevenRowDimerAngle_inverse_nat_le
#print axioms smallRecipientAngle_inverse_thirty

private theorem sevenRowDimerCenteredMoment_eq_integral {b : ℕ} (hb : 0 < b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z : Draw b, ENNReal.ofReal (dimerSpectralAngle z ^ j) ∂(μ b)) = ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) (k : ℕ) (hk : k ≤ 16) :
    Integrable (fun z : Draw b ↦ (1 - dimerSpectralAngle z) ^ k) (μ b) ∧
      (∫ z : Draw b, (1 - dimerSpectralAngle z) ^ k ∂(μ b)) = (singleGiftDimerCenteredMoment raw k : ℝ) := by
  have hNat (j : ℕ) (hj : j ≤ 16) : Integrable (fun z : Draw b ↦ dimerSpectralAngle z ^ j) (μ b) ∧
      (∫ z : Draw b, dimerSpectralAngle z ^ j ∂(μ b)) = (raw j : ℝ) := by
    have hM : Measurable (fun z : Draw b ↦ dimerSpectralAngle z ^ j) := measurable_dimerSpectralAngle.pow_const j
    have hNN : ∀ᵐ z : Draw b ∂(μ b), 0 ≤ dimerSpectralAngle z ^ j :=
      (sevenRowDimerAngle_pos_ae hb).mono fun _ hz ↦ pow_nonneg hz.le _
    have hInt : Integrable (fun z : Draw b ↦ dimerSpectralAngle z ^ j) (μ b) := by
      refine ⟨hM.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), hRaw j hj]
      exact ENNReal.ofReal_lt_top
    refine ⟨hInt, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hNN hM.aestronglyMeasurable, hRaw j hj,
      ENNReal.toReal_ofReal (by exact_mod_cast hRaw₀ j hj)]
  let f (j : ℕ) (z : Draw b) := (Nat.choose k j : ℝ) * (-1) ^ j * dimerSpectralAngle z ^ j
  have hj₁ (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : j ≤ 16 :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
  have hInt (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : Integrable (f j) (μ b) :=
    (hNat j (hj₁ j hj)).1.const_mul _
  have hBin (z : Draw b) : (1 - dimerSpectralAngle z) ^ k = ∑ j ∈ Finset.range (k + 1), f j z := by
    rw [show 1 - dimerSpectralAngle z = (-1 : ℝ) * dimerSpectralAngle z + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hBin]
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt]
  unfold singleGiftDimerCenteredMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [show (∫ z, f j z ∂(μ b)) = (Nat.choose k j : ℝ) * (-1) ^ j * raw j by
    unfold f
    rw [integral_const_mul, (hNat j (hj₁ j hj)).2]]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

def sevenRowDimerCutoffTail (b p : ℕ) (d : ℚ) (raw : ℕ → ℚ) (k : ℕ) : ℚ :=
  (d ^ k)⁻¹ * singleGiftDimerCenteredMoment raw 8 +
    sqrtUpper (singleGiftDimerCenteredMoment raw 16 * (d ^ (p - 2 * k) * sevenRowDimerInverseQ b p))

def sevenRowDimerCutoffAngularUpper (b p : ℕ) (d : ℚ) (raw : ℕ → ℚ) : ℚ :=
  ((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * singleGiftDimerCenteredMoment raw j).sum +
    (4 / 5 : ℚ) * (sevenRowDimerCutoffTail b p d raw 3 + 8 * sevenRowDimerCutoffTail b p d raw 2 +
      36 * sevenRowDimerCutoffTail b p d raw 1)

/-- The exact positive moments through degree sixteen and the analytic
integer inverse moment bound imply the rational angle certificate. -/
theorem sevenRowDimerAngle_inverse_le_of_table {b p : ℕ} (hb : p < b) (hp : p < 49)
    (hp₀ : 6 ≤ p) (d : ℚ) (hd : 0 < d) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z : Draw b, ENNReal.ofReal (dimerSpectralAngle z ^ j) ∂(μ b)) = ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) :
    (∫⁻ z : Draw b, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂(μ b)) ≤
      ENNReal.ofReal (sevenRowDimerCutoffAngularUpper b p d raw : ℝ) := by
  let C (j : ℕ) := (singleGiftDimerCenteredMoment raw j : ℝ)
  let B : ℝ := sevenRowDimerInverseQ b p
  have hCenter := sevenRowDimerCenteredMoment_eq_integral (Nat.zero_lt_of_lt hb) raw hRaw hRaw₀
  have hInverse := sevenRowDimerAngle_inverse_nat_le hb hp
  have hT := inverse_eightThird_lintegral_le_of_cutoff (μ b) measurable_dimerSpectralAngle
    (sevenRowDimerAngle_pos_ae (Nat.zero_lt_of_lt hb)) (d := (d : ℝ))
    (Rat.cast_pos.mpr hd) hp₀ C B hCenter hInverse.1 hInverse.2
  refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
  have hC₀ : 0 ≤ (singleGiftDimerCenteredMoment raw 16 : ℝ) := by
    rw [← (hCenter 16 (by decide)).2]
    exact integral_nonneg (fun _ ↦ by positivity)
  have hB₀ := sevenRowDimerInverseQ_nonneg b p
  have hTail (k : ℕ) : ((d : ℝ) ^ k)⁻¹ * C 8 + Real.sqrt (C 16 * ((d : ℝ) ^ (p - 2 * k) * B)) ≤
      (sevenRowDimerCutoffTail b p d raw k : ℝ) := by
    unfold sevenRowDimerCutoffTail
    push_cast
    apply add_le_add le_rfl
    have hnn : 0 ≤ (singleGiftDimerCenteredMoment raw 16 *
        (d ^ (p - 2 * k) * sevenRowDimerInverseQ b p) : ℚ) := by
      exact mul_nonneg (by exact_mod_cast hC₀) (mul_nonneg (pow_nonneg hd.le _) hB₀)
    simpa only [C, B, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using sqrt_le_sqrtUpper hnn
  unfold sevenRowDimerCutoffAngularUpper
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hTail 3) (mul_le_mul_of_nonneg_left (hTail 2) (by norm_num : (0 : ℝ) ≤ 8)))
    (mul_le_mul_of_nonneg_left (hTail 1) (by norm_num : (0 : ℝ) ≤ 36))) (by norm_num : (0 : ℝ) ≤ 4 / 5))

theorem smallRecipientAngle_inverse_le_of_table (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z : Draw 686, ENNReal.ofReal (dimerSpectralAngle z ^ j) ∂(μ 686)) = ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) :
    (∫⁻ z : Draw 686, ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂(μ 686)) ≤
      ENNReal.ofReal (smallRecipientCutoffAngularUpper raw : ℝ) :=
  sevenRowDimerAngle_inverse_le_of_table (by decide : 30 < 686) (by decide) (by decide)
    (13 / 25) (by norm_num) raw hRaw hRaw₀

#print axioms sevenRowDimerAngle_inverse_le_of_table
#print axioms smallRecipientAngle_inverse_le_of_table

private theorem giftRadial_eightThird_lintegral_eq {I : Type*} [Fintype I] {a n : ℕ}
    (hn : 3 < n) (hShape : a * Fintype.card I = n) :
    (∫⁻ z : Sample (Fin a × I), ENNReal.ofReal (gaussianWishartRadial z ^ (-(8 / 3 : ℝ)))
      ∂law (Fin a × I)) = ENNReal.ofReal (checkerboardSevenRadialMoment n (8 / 3)) := by
  have hm : 0 < a * Fintype.card I := by omega
  have hms : 0 < ((a * Fintype.card I : ℕ) : ℝ) + -(8 / 3 : ℝ) := by
    rw [hShape]
    have hn' : (3 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [gaussianWishartRadial_rpow_lintegral hm hms]
  simp only [hShape, neg_neg, ← sub_eq_add_neg, checkerboardSevenRadialMoment, mul_div_assoc]

/-- Two analytic radial majorants and a rational cube comparison turn
an upper bound for the angle into a bound for the original readout. -/
theorem singleGiftDimerNative_inverse_le_of_angle {a b : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    {u p : ℚ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hAngle : (∫⁻ z : DimerSpectralSample a 7 b 2 7,
      ENNReal.ofReal (dimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂dimerSpectralLaw a 7 b 2 7) ≤ ENNReal.ofReal (u : ℝ))
    (hNumeric : radialMajorantQ (a * 14) * radialMajorantQ (7 * b) * u ^ 3 ≤ p ^ 3) :
    (∫⁻ z : SingleGiftDimerNativeDrawWithRows a b,
      ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerNativeLawWithRows a b) ≤
      ENNReal.ofReal (p : ℝ) := by
  let R := checkerboardSevenRadialMoment (a * 14 : ℕ) (8 / 3)
  let S := checkerboardSevenRadialMoment (7 * b : ℕ) (8 / 3)
  let U : ℝ := u
  let P : ℝ := p
  have hA : 14 ≤ a * 14 := by omega
  have hB : 14 ≤ 7 * b := by omega
  have hA' : (14 : ℝ) ≤ (a * 14 : ℕ) := by exact_mod_cast hA
  have hB' : (14 : ℝ) ≤ (7 * b : ℕ) := by exact_mod_cast hB
  have h₀ (n : ℝ) (hn : 14 ≤ n) : 0 ≤ checkerboardSevenRadialMoment n (8 / 3) := by
    unfold checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos (show 0 < n - 8 / 3 by linarith),
      Real.Gamma_pos_of_pos (show 0 < n by linarith)]
  have hR : 0 ≤ R := h₀ _ hA'
  have hS : 0 ≤ S := h₀ _ hB'
  have hU : 0 ≤ U := Rat.cast_nonneg.mpr hu
  have hP : 0 ≤ P := Rat.cast_nonneg.mpr hp
  have hRc : R ^ 3 ≤ checkerboardSevenRadialMajorant (a * 14 : ℕ) :=
    checkerboardSeven_radial_cube_le_majorant hA'
  have hSc : S ^ 3 ≤ checkerboardSevenRadialMajorant (7 * b : ℕ) :=
    checkerboardSeven_radial_cube_le_majorant hB'
  have hCube : checkerboardSevenRadialMajorant (a * 14 : ℕ) * checkerboardSevenRadialMajorant (7 * b : ℕ) * U ^ 3 ≤ P ^ 3 := by
    simpa only [Rat.cast_mul, Rat.cast_pow, radialMajorantQ_cast, U, P] using
      (Rat.cast_le (K := ℝ).mpr hNumeric)
  have hBound : R * S * U ≤ P := by
    have hPower : (R * S * U) ^ 3 ≤ P ^ 3 := by
      rw [mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hRc hSc (pow_nonneg hS _) ((pow_nonneg hR 3).trans hRc))
        (pow_nonneg hU 3)).trans hCube
    by_contra! hh
    exact (not_lt_of_ge hPower) (pow_lt_pow_left₀ hh hP (by decide : 3 ≠ 0))
  rw [singleGiftDimerNative_rpow_factor ha (by omega),
    giftRadial_eightThird_lintegral_eq (I := Fin 7 × Fin 2) (a := a) (by omega : 3 < a * 14)
      (by simp [Fintype.card_prod]),
    giftRadial_eightThird_lintegral_eq (I := Fin 7) (a := b) (by omega : 3 < 7 * b) (by simp [Nat.mul_comm])]
  refine (mul_le_mul' le_rfl hAngle).trans ?_
  change ENNReal.ofReal R * ENNReal.ofReal S * ENNReal.ofReal U ≤ ENNReal.ofReal P
  rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR hS)]
  exact ENNReal.ofReal_le_ofReal hBound

#print axioms singleGiftDimerNative_inverse_le_of_angle

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
