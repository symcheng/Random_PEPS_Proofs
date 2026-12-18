import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorInverse

/-! Combine exact positive moments and the conditional donor comparison
with the checked inverse-power cutoff. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrt_le_sqrtUpper)

private theorem twoDonorDimerSevenRowInverseQ_nonneg (b p : ℕ) : 0 ≤ twoDonorDimerSevenRowInverseQ b p := by
  unfold twoDonorDimerSevenRowInverseQ sevenRowDimerInverseQ integerInverseRadialQ
  positivity

private theorem twoDonorDimerSevenRow_inverse_nat_le {b p : ℕ} (hb : p < b) (hp : p < 49) :
    Integrable (fun z : TwoDonorDimerDraw 7 b ↦ (twoDonorDimerSpectralAngle z ^ p)⁻¹)
      (twoDonorDimerLaw 7 b) ∧
    (∫ z : TwoDonorDimerDraw 7 b, (twoDonorDimerSpectralAngle z ^ p)⁻¹ ∂twoDonorDimerLaw 7 b) ≤
      (twoDonorDimerSevenRowInverseQ b p : ℝ) := by
  let g (z : TwoDonorDimerDraw 7 b) := (twoDonorDimerSpectralAngle z ^ p)⁻¹
  have hg : Measurable g := (measurable_twoDonorDimerSpectralAngle.pow_const _).inv
  have hL : (∫⁻ z, ENNReal.ofReal (g z) ∂twoDonorDimerLaw 7 b) ≤
      ENNReal.ofReal (twoDonorDimerSevenRowInverseQ b p : ℝ) := by
    simpa only [g, Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast] using
      twoDonorDimerSevenRow_inverse_nat_lintegral_le hb hp
  have hNN : ∀ᵐ z ∂twoDonorDimerLaw 7 b, 0 ≤ g z :=
    (twoDonorDimerSpectralAngle_pos_ae (by decide) (Nat.zero_lt_of_lt hb)).mono
      fun _ hz ↦ inv_nonneg.mpr (pow_nonneg hz.le _)
  have hI : Integrable g (twoDonorDimerLaw 7 b) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hg.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (twoDonorDimerSevenRowInverseQ_nonneg b p))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hL

private theorem twoDonorCenteredMoment_eq_integral {b : ℕ} (hb : 0 < b) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z : TwoDonorDimerDraw 7 b, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ j) ∂(twoDonorDimerLaw 7 b)) = ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) (k : ℕ) (hk : k ≤ 16) :
    Integrable (fun z : TwoDonorDimerDraw 7 b ↦ (1 - twoDonorDimerSpectralAngle z) ^ k) (twoDonorDimerLaw 7 b) ∧
      (∫ z : TwoDonorDimerDraw 7 b, (1 - twoDonorDimerSpectralAngle z) ^ k ∂(twoDonorDimerLaw 7 b)) = (singleGiftDimerCenteredMoment raw k : ℝ) := by
  have hNat (j : ℕ) (hj : j ≤ 16) : Integrable (fun z : TwoDonorDimerDraw 7 b ↦ twoDonorDimerSpectralAngle z ^ j) (twoDonorDimerLaw 7 b) ∧
      (∫ z : TwoDonorDimerDraw 7 b, twoDonorDimerSpectralAngle z ^ j ∂(twoDonorDimerLaw 7 b)) = (raw j : ℝ) := by
    have hM : Measurable (fun z : TwoDonorDimerDraw 7 b ↦ twoDonorDimerSpectralAngle z ^ j) := measurable_twoDonorDimerSpectralAngle.pow_const j
    have hNN : ∀ᵐ z : TwoDonorDimerDraw 7 b ∂(twoDonorDimerLaw 7 b), 0 ≤ twoDonorDimerSpectralAngle z ^ j :=
      (twoDonorDimerSpectralAngle_pos_ae (by decide) hb).mono fun _ hz ↦ pow_nonneg hz.le _
    have hInt : Integrable (fun z : TwoDonorDimerDraw 7 b ↦ twoDonorDimerSpectralAngle z ^ j) (twoDonorDimerLaw 7 b) := by
      refine ⟨hM.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz), hRaw j hj]
      exact ENNReal.ofReal_lt_top
    refine ⟨hInt, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hNN hM.aestronglyMeasurable, hRaw j hj,
      ENNReal.toReal_ofReal (by exact_mod_cast hRaw₀ j hj)]
  let f (j : ℕ) (z : TwoDonorDimerDraw 7 b) := (Nat.choose k j : ℝ) * (-1) ^ j * twoDonorDimerSpectralAngle z ^ j
  have hj₁ (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : j ≤ 16 :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
  have hInt (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : Integrable (f j) (twoDonorDimerLaw 7 b) :=
    (hNat j (hj₁ j hj)).1.const_mul _
  have hBin (z : TwoDonorDimerDraw 7 b) : (1 - twoDonorDimerSpectralAngle z) ^ k = ∑ j ∈ Finset.range (k + 1), f j z := by
    rw [show 1 - twoDonorDimerSpectralAngle z = (-1 : ℝ) * twoDonorDimerSpectralAngle z + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mul_pow, one_pow, mul_one]
    ring
  simp_rw [hBin]
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  rw [integral_finsetSum _ hInt]
  unfold singleGiftDimerCenteredMoment
  rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [show (∫ z, f j z ∂(twoDonorDimerLaw 7 b)) = (Nat.choose k j : ℝ) * (-1) ^ j * raw j by
    unfold f
    rw [integral_const_mul, (hNat j (hj₁ j hj)).2]]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

/-- The exact positive moments through degree sixteen and the analytic
integer inverse moment bound imply the rational angle certificate. -/
theorem twoDonorDimerSevenRow_inverse_le_of_table {b p : ℕ} (hb : p < b) (hp : p < 49)
    (hp₀ : 6 ≤ p) (d : ℚ) (hd : 0 < d) (raw : ℕ → ℚ)
    (hRaw : ∀ j ≤ 16,
      (∫⁻ z : TwoDonorDimerDraw 7 b, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ j) ∂(twoDonorDimerLaw 7 b)) = ENNReal.ofReal (raw j : ℝ))
    (hRaw₀ : ∀ j ≤ 16, 0 ≤ raw j) :
    (∫⁻ z : TwoDonorDimerDraw 7 b, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂(twoDonorDimerLaw 7 b)) ≤
      ENNReal.ofReal (twoDonorDimerSevenRowCutoffUpper b p d raw : ℝ) := by
  let C (j : ℕ) := (singleGiftDimerCenteredMoment raw j : ℝ)
  let B : ℝ := twoDonorDimerSevenRowInverseQ b p
  have hCenter := twoDonorCenteredMoment_eq_integral (Nat.zero_lt_of_lt hb) raw hRaw hRaw₀
  have hInverse := twoDonorDimerSevenRow_inverse_nat_le hb hp
  have hT := inverse_eightThird_lintegral_le_of_cutoff (twoDonorDimerLaw 7 b) measurable_twoDonorDimerSpectralAngle
    (twoDonorDimerSpectralAngle_pos_ae (by decide) (Nat.zero_lt_of_lt hb)) (d := (d : ℝ))
    (Rat.cast_pos.mpr hd) hp₀ C B hCenter hInverse.1 hInverse.2
  refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
  have hC₀ : 0 ≤ (singleGiftDimerCenteredMoment raw 16 : ℝ) := by
    rw [← (hCenter 16 (by decide)).2]
    exact integral_nonneg (fun _ ↦ by positivity)
  have hB₀ := twoDonorDimerSevenRowInverseQ_nonneg b p
  have hTail (k : ℕ) : ((d : ℝ) ^ k)⁻¹ * C 8 + Real.sqrt (C 16 * ((d : ℝ) ^ (p - 2 * k) * B)) ≤
      (twoDonorDimerSevenRowCutoffTail b p d raw k : ℝ) := by
    unfold twoDonorDimerSevenRowCutoffTail
    push_cast
    apply add_le_add le_rfl
    have hnn : 0 ≤ (singleGiftDimerCenteredMoment raw 16 *
        (d ^ (p - 2 * k) * twoDonorDimerSevenRowInverseQ b p) : ℚ) := by
      exact mul_nonneg (by exact_mod_cast hC₀) (mul_nonneg (pow_nonneg hd.le _) hB₀)
    simpa only [C, B, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using sqrt_le_sqrtUpper hnn
  unfold twoDonorDimerSevenRowCutoffUpper
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hTail 3) (mul_le_mul_of_nonneg_left (hTail 2) (by norm_num : (0 : ℝ) ≤ 8)))
    (mul_le_mul_of_nonneg_left (hTail 1) (by norm_num : (0 : ℝ) ≤ 36))) (by norm_num : (0 : ℝ) ≤ 4 / 5))

#print axioms twoDonorDimerSevenRow_inverse_le_of_table

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
