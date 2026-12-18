import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorAngleBound
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorRadial
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorSpectrum
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorWideRawArithmetic

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem twoDonorWideVerifiedRawMoment_eq (k : ℕ) (hk : k ≤ 16) :
    twoDonorWideVerifiedRawMoment k =
      (28 : ℚ) ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℚ) *
        twoDonorDimerAveragedBellTable 7 686 k := by
  let F (key : List ℕ) := dimerCachedTraceTable 7 686 key * dimerCachedTraceTable 2 7 key *
    dimerCachedTraceTable 2 7 key
  have hBell : ((dimerFastBellRows 7 k).map (fun r ↦ r.2 * F r.1)).sum =
      ((dimerBellCycleRows 7 k).map (fun r ↦ r.2 * F (dimerReducedCycleKey r.1))).sum :=
    dimerFastBellRows_eval 7 k F
  unfold twoDonorWideVerifiedRawMoment
  simp_rw [← smallRecipientBellRows_eq k hk, wideSingleGiftDimerCertifiedTraceProduct_eq]
  change _ * ((dimerFastBellRows 7 k).map (fun r ↦ r.2 * F r.1)).sum = _
  rw [hBell]
  congr 1
  unfold twoDonorDimerAveragedBellTable
  congr 1
  apply List.map_congr_left
  intro r hr
  have hp := (dimerBellCycleRows_valid 7 k r hr).2
  unfold F
  rw [dimerCachedTraceTable_eq, dimerCachedTraceTable_eq,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 7) (by decide : 7 ≤ 686) r.1 hp,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 2) (by decide : 2 ≤ 7) r.1 hp]
  ring

/-- The values used in the numerical comparison are the exact
moments of the original compressed two-donor Gaussian angle. -/
theorem twoDonorWideRawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    (∫⁻ z : TwoDonorDimerDraw 7 686, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ k)
      ∂twoDonorDimerLaw 7 686) = ENNReal.ofReal (twoDonorWideRawCertificate k : ℝ) := by
  rw [twoDonorWideRawCertificate_evaluation k hk, twoDonorWideVerifiedRawMoment_eq k hk]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    show 7 * 28 = 196 by decide, Nat.cast_ofNat] using
    twoDonorDimerSpectralAngle_nat_lintegral_eq_table (by decide : 0 < 7) (by decide : 7 ≤ 686) k

private theorem twoDonorWideRawCertificate_nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ twoDonorWideRawCertificate k := by
  interval_cases k <;> decide +kernel

/-- The original independent Gaussian tensors at the manuscript
endpoint `(7,686,2)` satisfy the inverse eight-thirds bound. -/
theorem twoDonorWideDimerNative_inverse_endpoint :
    (∫⁻ z : TwoDonorDimerNativeDraw 7 686,
      ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ))) ∂twoDonorDimerNativeLaw 7 686) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (0, 2))) 2 : ℝ) := by
  refine twoDonorDimerNative_inverse_le_of_angle (by decide : 0 < 7) (by decide : 2 ≤ 686)
    (u := twoDonorDimerSevenRowCutoffUpper 686 28 (47 / 100) twoDonorWideRawCertificate)
    (by decide +kernel) (by decide +kernel) ?_ twoDonorWideRawCertificate_cube_check
  exact twoDonorDimerSevenRow_inverse_le_of_table (by decide : 28 < 686) (by decide) (by decide)
    (47 / 100) (by norm_num) twoDonorWideRawCertificate twoDonorWideRawCertificate_eq_moment
    twoDonorWideRawCertificate_nonneg

theorem twoDonorWideDimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (0, 2))) 2 = 10381312 / 10 ^ 7 := by
  decide +kernel

#print axioms twoDonorWideRawCertificate_eq_moment
#print axioms twoDonorWideDimerNative_inverse_endpoint
#print axioms twoDonorWideDimer_endpoint_value

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
