import PEPSProofs.CheckerboardSevenGiftDimer98SmallRecipientRawArithmetic

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem smallRecipient98RawCertificate_nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ smallRecipient98RawCertificate k := by
  interval_cases k <;> decide +kernel

/-- The original three independent Gaussian tensors at the manuscript
endpoint `(7,98,1)` satisfy the stated inverse eight-thirds bound. -/
theorem smallRecipient98DimerNative_inverse_endpoint :
    (∫⁻ z : SingleGiftDimerNativeDrawWithRows 7 98,
      ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerNativeLawWithRows 7 98) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (0, 1))) 1 : ℝ) := by
  refine singleGiftDimerNative_inverse_le_of_angle (by decide : 0 < 7) (by decide : 2 ≤ 98)
    (u := sevenRowDimerCutoffAngularUpper 98 30 (47 / 100) smallRecipient98RawCertificate)
    (by decide +kernel) (by decide +kernel) ?_ smallRecipient98RawCertificate_cube_check
  exact sevenRowDimerAngle_inverse_le_of_table (by decide : 30 < 98) (by decide) (by decide)
    (47 / 100) (by norm_num) smallRecipient98RawCertificate smallRecipient98RawCertificate_eq_moment
    smallRecipient98RawCertificate_nonneg

theorem smallRecipient98Dimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (0, 1))) 1 = 10743216 / 10 ^ 7 := by
  decide +kernel

#print axioms smallRecipient98DimerNative_inverse_endpoint
#print axioms smallRecipient98Dimer_endpoint_value

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
