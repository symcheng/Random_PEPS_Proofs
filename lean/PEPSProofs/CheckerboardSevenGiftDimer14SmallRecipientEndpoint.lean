import PEPSProofs.CheckerboardSevenGiftDimer14SmallRecipientBounds
import PEPSProofs.CheckerboardSevenGiftDimer14SmallRecipientRawArithmetic

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem narrowSevenRowRawCertificate_nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ narrowSevenRowRawCertificate k := by
  interval_cases k <;> decide +kernel

/-- The original three independent Gaussian tensors at the manuscript
endpoint `(7,14,1)` satisfy the stated inverse eight-thirds bound. -/
theorem narrowSevenRowDimerNative_inverse_endpoint :
    (∫⁻ z : SingleGiftDimerNativeDrawWithRows 7 14,
      ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerNativeLawWithRows 7 14) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (0, 0))) 1 : ℝ) := by
  refine singleGiftDimerNative_inverse_le_of_angle (by decide : 0 < 7) (by decide : 2 ≤ 14)
    (u := narrowSevenRowAngularUpper narrowSevenRowRawCertificate)
    (by decide +kernel) (by decide +kernel) ?_ narrowSevenRowRawCertificate_cube_check
  exact narrowSevenRowAngle_inverse_le_of_table narrowSevenRowRawCertificate
    narrowSevenRowRawCertificate_eq_moment narrowSevenRowRawCertificate_nonneg

theorem narrowSevenRowDimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (0, 0))) 1 = 11498646 / 10 ^ 7 := by
  decide +kernel

#print axioms narrowSevenRowDimerNative_inverse_endpoint
#print axioms narrowSevenRowDimer_endpoint_value

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
