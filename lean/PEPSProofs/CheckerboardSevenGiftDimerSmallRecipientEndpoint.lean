import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBounds
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientNative
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic0
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic1
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic2
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic3
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic4

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (radialMajorantQ radialMajorantQ_cast)

private theorem smallRecipientRawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    smallRecipientRawCertificate k = smallRecipientVerifiedRawMoment k := by
  by_cases h₀ : k < 11
  · exact smallRecipientRawCertificate_evaluation_0 k h₀
  by_cases h₁ : k < 14
  · exact smallRecipientRawCertificate_evaluation_1 k (by omega) h₁
  by_cases h₂ : k < 15
  · exact smallRecipientRawCertificate_evaluation_2 k (by omega) h₂
  by_cases h₃ : k < 16
  · exact smallRecipientRawCertificate_evaluation_3 k (by omega) h₃
  exact smallRecipientRawCertificate_evaluation_4 k (by omega) (by omega)

/-- All raw moments in the cutoff certificate come from the
independent normalized Gaussian matrices of the retained dimer. -/
theorem smallRecipientRawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    (∫⁻ z : DimerSpectralSample 7 7 686 2 7, ENNReal.ofReal (dimerSpectralAngle z ^ k)
      ∂dimerSpectralLaw 7 7 686 2 7) = ENNReal.ofReal (smallRecipientRawCertificate k : ℝ) := by
  rw [smallRecipientRawCertificate_evaluation k hk, smallRecipientVerifiedRawMoment_eq k hk]
  have h := dimerSpectralAngle_nat_lintegral_eq_table (a := 7) (D := 7) (b := 686) (K := 2) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) k
  simpa only [smallRecipientDimerRawMoment, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, show 7 * 2 = 14 by decide, show 7 * 14 = 98 by decide, Nat.cast_ofNat] using h

private theorem smallRecipientRawCertificate_nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ smallRecipientRawCertificate k := by
  interval_cases k <;> decide +kernel

private theorem radial_eightThird_lintegral_eq {I : Type*} [Fintype I] {a n : ℕ}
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

/-- The original three independent Gaussian tensors at the manuscript
endpoint `(7,686,1)` satisfy the stated inverse eight-thirds bound. -/
theorem smallRecipientDimerNative_inverse_endpoint :
    (∫⁻ z : SingleGiftDimerNativeDrawWithRows 7 686,
      ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerNativeLawWithRows 7 686) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (0, 2))) 1 : ℝ) := by
  let R := checkerboardSevenRadialMoment 98 (8 / 3)
  let S := checkerboardSevenRadialMoment 4802 (8 / 3)
  let U : ℝ := smallRecipientCutoffAngularUpper smallRecipientRawCertificate
  let P : ℝ := checkerboardSevenInverseEndpoint (.inr (.inr (0, 2))) 1
  have h₀ (n : ℝ) (hn : 14 ≤ n) : 0 ≤ checkerboardSevenRadialMoment n (8 / 3) := by
    unfold checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos (show 0 < n - 8 / 3 by linarith),
      Real.Gamma_pos_of_pos (show 0 < n by linarith)]
  have hR : 0 ≤ R := h₀ _ (by norm_num)
  have hS : 0 ≤ S := h₀ _ (by norm_num)
  have hU : 0 ≤ U := Rat.cast_nonneg.mpr
    (by decide +kernel : 0 ≤ smallRecipientCutoffAngularUpper smallRecipientRawCertificate)
  have hP : 0 ≤ P := Rat.cast_nonneg.mpr
    (by decide +kernel : 0 ≤ checkerboardSevenInverseEndpoint (.inr (.inr (0, 2))) 1)
  have hRc : R ^ 3 ≤ checkerboardSevenRadialMajorant 98 :=
    checkerboardSeven_radial_cube_le_majorant (by norm_num)
  have hSc : S ^ 3 ≤ checkerboardSevenRadialMajorant 4802 :=
    checkerboardSeven_radial_cube_le_majorant (by norm_num)
  have hCube : checkerboardSevenRadialMajorant 98 * checkerboardSevenRadialMajorant 4802 * U ^ 3 ≤ P ^ 3 := by
    simpa only [Rat.cast_mul, Rat.cast_pow, radialMajorantQ_cast, Nat.cast_ofNat, U, P] using
      (Rat.cast_le (K := ℝ).mpr smallRecipientRawCertificate_cube_check)
  have hBound : R * S * U ≤ P := by
    have hPower : (R * S * U) ^ 3 ≤ P ^ 3 := by
      rw [mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hRc hSc (pow_nonneg hS _) ((pow_nonneg hR 3).trans hRc))
        (pow_nonneg hU 3)).trans hCube
    by_contra! hh
    exact (not_lt_of_ge hPower) (pow_lt_pow_left₀ hh hP (by decide : 3 ≠ 0))
  rw [singleGiftDimerNative_rpow_factor (by decide : 0 < 7) (by decide : 0 < 686),
    radial_eightThird_lintegral_eq (I := Fin 7 × Fin 2) (a := 7) (by decide : 3 < 98) (by decide),
    radial_eightThird_lintegral_eq (I := Fin 7) (a := 686) (by decide : 3 < 4802) (by decide)]
  refine (mul_le_mul' le_rfl (smallRecipientAngle_inverse_le_of_table smallRecipientRawCertificate
    smallRecipientRawCertificate_eq_moment smallRecipientRawCertificate_nonneg)).trans ?_
  change ENNReal.ofReal R * ENNReal.ofReal S * ENNReal.ofReal U ≤ ENNReal.ofReal P
  rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR hS)]
  exact ENNReal.ofReal_le_ofReal hBound

theorem smallRecipientDimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (0, 2))) 1 = 10640258 / 10 ^ 7 := by
  decide +kernel

#print axioms smallRecipientRawCertificate_eq_moment
#print axioms smallRecipientDimerNative_inverse_endpoint
#print axioms smallRecipientDimer_endpoint_value

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
