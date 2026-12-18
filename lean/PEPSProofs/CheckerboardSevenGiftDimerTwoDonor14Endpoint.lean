import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorInverse
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorRadial
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonor14RawArithmetic

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem twoDonor14RawCertificate_nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ twoDonor14RawCertificate k := by
  interval_cases k <;> decide +kernel

/-- The original independent Gaussian tensors at the manuscript
endpoint `(7,14,2)` satisfy the inverse eight-thirds bound. -/
theorem twoDonor14DimerNative_inverse_endpoint :
    (∫⁻ z : TwoDonorDimerNativeDraw 7 14,
      ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ))) ∂twoDonorDimerNativeLaw 7 14) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (0, 0))) 2 : ℝ) := by
  refine twoDonorDimerNative_inverse_le_of_angle (by decide : 0 < 7) (by decide : 2 ≤ 14)
    (u := narrowSevenRowAngularUpperOfInverseSix (twoDonorDimerSevenRowInverseQ 14 6) twoDonor14RawCertificate)
    (by decide +kernel) (by decide +kernel) ?_ twoDonor14RawCertificate_cube_check
  refine narrowSevenRowAngle_inverse_le_of_raw_moments measurable_twoDonorDimerSpectralAngle
    (twoDonorDimerSpectralAngle_pos_ae (by decide : 0 < 7) (by decide : 0 < 14))
    twoDonor14RawCertificate twoDonor14RawCertificate_eq_moment twoDonor14RawCertificate_nonneg
    (twoDonorDimerSevenRowInverseQ 14 6) (by decide +kernel) ?_
  simpa only [Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast] using
    twoDonorDimerSevenRow_inverse_nat_lintegral_le (by decide : 6 < 14) (by decide : 6 < 49)

theorem twoDonor14Dimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (0, 0))) 2 = 11092500 / 10 ^ 7 := by
  decide +kernel

#print axioms twoDonor14DimerNative_inverse_endpoint
#print axioms twoDonor14Dimer_endpoint_value

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
