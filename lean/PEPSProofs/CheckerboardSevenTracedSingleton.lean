import PEPSProofs.CheckerboardSevenTracedSingletonArithmetic
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientAngular
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientCutoff

/-! Traced singleton with two incoming directions in the proof of
`ext:thm:checkerboardseven`. The recipient has two physical rows and
two previously removed bonds, hence 98 Gaussian rows. Each donor
compresses to a two-dimensional normalized Wishart factor. The product
angle has the same law as the existing two-spectrum angle with both
spectra of size two, with no extra radial factor from either donor. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal Kronecker Matrix MatrixOrder ComplexOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (radialMajorantQ_cast)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrt_le_sqrtUpper)

namespace TracedSingleton

private abbrev Donors := Sample (Fin 7 × Fin 2) × Sample (Fin 7 × Fin 2)
private abbrev ν := (law (Fin 7 × Fin 2)).prod (law (Fin 7 × Fin 2))
private abbrev Draw := DimerSpectralSample 98 2 7 2 7
private abbrev μ := dimerSpectralLaw 98 2 7 2 7
private abbrev X := (dimerSpectralAngle : Draw → ℝ)

private def density (y : Donors) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2

private theorem density_psd (y : Donors) : (density y).PosSemidef :=
  (normalizedGaussianWishart_posSemidef y.1).kronecker (normalizedGaussianWishart_posSemidef y.2)

private theorem donors_trace_one : ∀ᵐ y : Donors ∂ν,
    (normalizedGaussianWishart y.1).trace = 1 ∧ (normalizedGaussianWishart y.2).trace = 1 := by
  have h := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2) (by decide : 0 < 7)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with y h₁ h₂
  exact ⟨normalizedGaussianWishart_trace y.1 h₁, normalizedGaussianWishart_trace y.2 h₂⟩

private theorem density_trace_one : ∀ᵐ y : Donors ∂ν, (density y).trace = 1 :=
  donors_trace_one.mono fun y h ↦ by rw [density, Matrix.trace_kronecker, h.1, h.2, one_mul]

private theorem angle_pos : ∀ᵐ z ∂μ, 0 < X z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_dimerSpectralAngle)).mpr
  filter_upwards [density_trace_one] with y hy
  filter_upwards [gaussianProbeTrace_ae_pos_of_pos (by decide : 0 < 98) (density y) (density_psd y) hy,
    gaussianProbeMatrix_trace_re_ae_pos (I := Fin 2 × Fin 2) (by decide : 0 < 98)] with x hx ht
  change 0 < recipientAngle (density y) x
  unfold recipientAngle gaussianWishartNormalizedProbe
  have hOne : gaussianProbeTrace (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x =
      (gaussianProbeMatrix x).trace.re := by simp only [gaussianProbeTrace, Matrix.one_mul]
  rw [hOne]
  exact mul_pos (by norm_num [Fintype.card_prod]) (div_pos hx ht)

/-- Evaluate the native angular moments by integrating the conditional
determinant coefficient against the two independent donor matrices. -/
private theorem raw_integral (k : ℕ) (hk : k ≤ 16) :
    Integrable (fun z ↦ X z ^ k) μ ∧ (∫ z, X z ^ k ∂μ) = (tracedSingletonRaw k : ℝ) := by
  let c : ℝ := 4 ^ k * k.factorial / ((392 : ℕ).ascFactorial k : ℕ)
  let f (y : Donors) := c * coefficientWeight 98 6 k 0 0 y
  have hc : 0 ≤ c := by unfold c; positivity
  have hf₀ : 0 ≤ᵐ[ν] f := by
    filter_upwards [donors_trace_one] with y hy
    unfold f coefficientWeight donorDet
    simp only [pow_zero, one_mul]
    exact mul_nonneg hc (twoGift_conditional_angular_nat_lintegral (by decide : 0 < 98)
      _ _ (normalizedGaussianWishart_posSemidef y.1) (normalizedGaussianWishart_posSemidef y.2)
      hy.1 hy.2 k).1
  have hf : Integrable f ν :=
    (coefficientWeight_integrable (by decide : 0 < 98) (by decide : 0 < 6) k 0 0).const_mul _
  have hMoment : (∫ y, f y ∂ν) = (tracedSingletonRaw k : ℝ) := by
    unfold f
    rw [integral_const_mul, coefficientWeight_integral (by decide : 0 < 98) (by decide : 0 < 6)
      k 0 0 (by omega : k + 0 ≤ 16) (by omega : k + 0 ≤ 16)]
    unfold c tracedSingletonRaw
    push_cast
    rfl
  have hL : (∫⁻ z, ENNReal.ofReal (X z ^ k) ∂μ) = ENNReal.ofReal (tracedSingletonRaw k : ℝ) := by
    rw [lintegral_prod _ (measurable_dimerSpectralAngle.pow_const k).ennreal_ofReal.aemeasurable,
      ← hMoment, ofReal_integral_eq_lintegral_ofReal hf hf₀]
    apply lintegral_congr_ae
    filter_upwards [donors_trace_one] with y hy
    change (∫⁻ x, ENNReal.ofReal (recipientAngle (density y) x ^ k) ∂law (Fin 98 × (Fin 2 × Fin 2))) = _
    rw [density, (twoGift_conditional_angular_nat_lintegral (by decide : 0 < 98) _ _
      (normalizedGaussianWishart_posSemidef y.1) (normalizedGaussianWishart_posSemidef y.2) hy.1 hy.2 k).2]
    congr 1
    unfold f c coefficientWeight donorDet
    simp only [pow_zero, one_mul, show 98 * 4 = 392 by decide]
    ring
  have hNN : ∀ᵐ z ∂μ, 0 ≤ X z ^ k := angle_pos.mono fun _ hz ↦ pow_nonneg hz.le _
  have hInt : Integrable (fun z ↦ X z ^ k) μ := by
    refine ⟨(measurable_dimerSpectralAngle.pow_const k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hInt.aestronglyMeasurable, hL, ENNReal.toReal_ofReal]
  rw [← hMoment]
  exact integral_nonneg_of_ae hf₀

private theorem centered_integral (k : ℕ) (hk : k ≤ 16) :
    Integrable (fun z ↦ (1 - X z) ^ k) μ ∧
    (∫ z, (1 - X z) ^ k ∂μ) = (singleGiftDimerCenteredMoment tracedSingletonRaw k : ℝ) := by
  let f (j : ℕ) (z : Draw) := (k.choose j : ℝ) * (-1) ^ j * X z ^ j
  have hj₁ (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : j ≤ 16 :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
  have hInt (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : Integrable (f j) μ :=
    (raw_integral j (hj₁ j hj)).1.const_mul _
  have hBin (z : Draw) : (1 - X z) ^ k = ∑ j ∈ Finset.range (k + 1), f j z := by
    rw [show 1 - X z = (-1 : ℝ) * X z + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hBin]
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt]
  unfold singleGiftDimerCenteredMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  unfold f
  rw [integral_const_mul, (raw_integral j (hj₁ j hj)).2]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

private theorem gamma_six (n : ℕ) (hn : 6 < n) :
    Real.Gamma n / Real.Gamma ((n : ℝ) - 6) = ((n - 6).ascFactorial 6 : ℝ) := by
  have h := wishartGammaRatio_eq_ascFactorial (p := n - 6) (D := 1)
    (by simp only [Nat.mul_one]; omega) 6
  simp only [wishartGammaRatio, Nat.mul_one] at h
  rw [← Nat.cast_add, Nat.sub_add_cancel hn.le, Nat.cast_sub hn.le, Nat.cast_ofNat] at h
  exact h

private theorem beta_six_le :
    (4 : ℝ) ^ (-(↑(6 : ℕ) : ℝ)) * (Real.Gamma (98 - 6) * Real.Gamma 392 /
      (Real.Gamma 98 * Real.Gamma (392 - 6))) ≤ 2 := by
  have h₁ := gamma_six 98 (by decide)
  have h₂ := gamma_six 392 (by decide)
  simp only [Nat.cast_ofNat] at h₁ h₂
  calc
    _ = ((392 - 6).ascFactorial 6 : ℝ) / (4 ^ 6 * ((98 - 6).ascFactorial 6 : ℝ)) := by
      rw [← h₂, ← h₁, Real.rpow_neg (by positivity), Real.rpow_natCast]
      field_simp [(Real.Gamma_pos_of_pos (by norm_num : 0 < (98 : ℝ) - 6)).ne',
        (Real.Gamma_pos_of_pos (by norm_num : 0 < (392 : ℝ) - 6)).ne',
        (Real.Gamma_pos_of_pos (by norm_num : 0 < (98 : ℝ))).ne']
    _ ≤ 2 := by norm_num [Nat.ascFactorial]

private theorem inverse_six :
    Integrable (fun z ↦ (X z ^ 6)⁻¹) μ ∧ (∫ z, (X z ^ 6)⁻¹ ∂μ) ≤ 2 := by
  let g (z : Draw) := (X z ^ 6)⁻¹
  have hg : Measurable g := (measurable_dimerSpectralAngle.pow_const _).inv
  have hL : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal 2 := by
    rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : Donors, ENNReal.ofReal 2 ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [density_trace_one] with y hy
        have h := checkerboardSeven_fixedDensity_angular_inverse_le (by decide : 6 < 98)
          (by decide) (density y) (density_psd y) hy
        change (∫⁻ x, ENNReal.ofReal (recipientAngle (density y) x ^ (-(↑(6 : ℕ) : ℝ)))
            ∂law (Fin 98 × (Fin 2 × Fin 2))) ≤ ENNReal.ofReal ((4 : ℝ) ^ (-(↑(6 : ℕ) : ℝ))) *
          ENNReal.ofReal (Real.Gamma (98 - 6) * Real.Gamma 392 /
            (Real.Gamma 98 * Real.Gamma (392 - 6))) at h
        rw [← ENNReal.ofReal_mul (by positivity)] at h
        change (∫⁻ x, ENNReal.ofReal ((recipientAngle (density y) x ^ 6)⁻¹)
            ∂law (Fin 98 × (Fin 2 × Fin 2))) ≤ ENNReal.ofReal 2
        simpa only [Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast] using
          h.trans (ENNReal.ofReal_le_ofReal beta_six_le)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hNN : ∀ᵐ z ∂μ, 0 ≤ g z := angle_pos.mono fun _ hz ↦ inv_nonneg.mpr (pow_nonneg hz.le _)
  have hI : Integrable g μ := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hg.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hL

private theorem angle_inverse_le :
    (∫⁻ z, ENNReal.ofReal (X z ^ (-(8 / 3 : ℝ))) ∂μ) ≤
      ENNReal.ofReal (tracedSingletonAngularUpper : ℝ) := by
  let C := singleGiftDimerCenteredMoment tracedSingletonRaw
  have h := inverse_eightThird_lintegral_le_of_cutoff μ measurable_dimerSpectralAngle angle_pos
    (by norm_num : (0 : ℝ) < 1) (by decide : 6 ≤ 6) (fun j ↦ (C j : ℝ)) 2
    centered_integral inverse_six.1 inverse_six.2
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hNN : 0 ≤ (C 16 : ℝ) := by
    rw [show (C 16 : ℝ) = ∫ z, (1 - X z) ^ 16 ∂μ from (centered_integral 16 le_rfl).2.symm]
    exact integral_nonneg (fun _ ↦ by positivity)
  have hS := sqrt_le_sqrtUpper (mul_nonneg (Rat.cast_nonneg.mp hNN) (by norm_num : (0 : ℚ) ≤ 2))
  simp only [C, Rat.cast_mul, Rat.cast_ofNat] at hS
  simp only [C, tracedSingletonAngularUpper]
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, one_pow, inv_one, one_mul]
  apply add_le_add le_rfl
  linear_combination 36 * hS

private theorem radial_factor :
    (∫⁻ z : Draw, ENNReal.ofReal (gaussianProbeTrace (density z.1) z.2 ^ (-(8 / 3 : ℝ))) ∂μ) =
      ENNReal.ofReal (checkerboardSevenRadialMoment 392 (8 / 3)) *
        ∫⁻ z, ENNReal.ofReal (X z ^ (-(8 / 3 : ℝ))) ∂μ := by
  let R := ENNReal.ofReal (checkerboardSevenRadialMoment 392 (8 / 3))
  let Q (z : Draw) := ENNReal.ofReal (X z ^ (-(8 / 3 : ℝ)))
  have hQ : Measurable Q := (measurable_dimerSpectralAngle.pow_const _).ennreal_ofReal
  have hP : Measurable (fun z : Draw ↦ gaussianProbeTrace (density z.1) z.2) := by
    apply measurable_probeTrace_joint
    intro i j
    exact ((measurable_dimerNormalized_entry i.1 j.1).comp measurable_fst).mul
      ((measurable_dimerNormalized_entry i.2 j.2).comp measurable_snd)
  have h := gaussianWishartRadial_rpow_lintegral (I := Fin 2 × Fin 2) (p := 98) (s := -(8 / 3 : ℝ))
    (by decide) (by norm_num [Fintype.card_prod])
  have hRad : (∫⁻ x : Sample (Fin 98 × (Fin 2 × Fin 2)),
      ENNReal.ofReal (gaussianWishartRadial x ^ (-(8 / 3 : ℝ))) ∂law (Fin 98 × (Fin 2 × Fin 2))) = R := by
    convert h using 1
    simp only [R, checkerboardSevenRadialMoment, neg_neg, sub_eq_add_neg]
    norm_num [Fintype.card_prod]
    ring
  rw [lintegral_prod _ (hP.pow_const _).ennreal_ofReal.aemeasurable,
    lintegral_prod _ hQ.aemeasurable, ← lintegral_const_mul R hQ.lintegral_prod_right']
  apply lintegral_congr
  intro y
  rw [recipientProbe_radial_angle_lintegral (by decide : 0 < 98) _ (density_psd y), hRad]
  rfl

end TracedSingleton

open TracedSingleton

/-- The traced black singleton with `(a,b,h) = (98,0,2)` for the dimension-seven
sampler. Both native donors and the recipient are independent Gaussian draws. -/
theorem native_traced_twoGift_endpoint :
    (∫⁻ z : (Sample (Fin 2 × Fin 7) × Sample (Fin 2 × Fin 7)) × Sample (Fin 98 × (Fin 7 × Fin 7)),
      ENNReal.ofReal (gaussianProbeTrace (donorDensity z.1.1 ⊗ₖ donorDensity z.1.2) z.2 ^ (-(8 / 3 : ℝ)))
      ∂((law (Fin 2 × Fin 7)).prod (law (Fin 2 × Fin 7))).prod (law (Fin 98 × (Fin 7 × Fin 7)))) ≤
      ENNReal.ofReal (101830 / 100000 : ℝ) := by
  let f (t : ℝ) := ENNReal.ofReal (t ^ (-(8 / 3 : ℝ)))
  have hf : Measurable f := ((measurable_id' (α := ℝ)).pow_const _).ennreal_ofReal
  refine (native_twoGift_lintegral (D := 7) (by decide) 98 f hf).le.trans ?_
  change (∫⁻ z : Draw, ENNReal.ofReal (gaussianProbeTrace (density z.1) z.2 ^ (-(8 / 3 : ℝ))) ∂μ) ≤ _
  rw [radial_factor]
  refine (mul_le_mul' le_rfl angle_inverse_le).trans ?_
  let R := checkerboardSevenRadialMoment 392 (8 / 3)
  let U : ℝ := tracedSingletonAngularUpper
  have hR : 0 ≤ R := by
    unfold R checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos (by norm_num : 0 < (392 : ℝ) - 8 / 3),
      Real.Gamma_pos_of_pos (by norm_num : 0 < (392 : ℝ))]
  have hU : 0 ≤ U := Rat.cast_nonneg.mpr tracedSingleton_numeric_check.1
  have hQ : checkerboardSevenRadialMajorant 392 * U ^ 3 ≤ (101830 / 100000 : ℝ) ^ 3 := by
    simpa only [U, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat,
      radialMajorantQ_cast, Nat.cast_ofNat] using (Rat.cast_le (K := ℝ).mpr tracedSingleton_numeric_check.2)
  have hCube : (R * U) ^ 3 ≤ (101830 / 100000 : ℝ) ^ 3 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (checkerboardSeven_radial_cube_le_majorant (by norm_num : (14 : ℝ) ≤ 392))
      (pow_nonneg hU _)).trans hQ
  rw [← ENNReal.ofReal_mul hR]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  exact (not_lt_of_ge hCube) (pow_lt_pow_left₀ hlt (by norm_num) (by decide : 3 ≠ 0))

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
