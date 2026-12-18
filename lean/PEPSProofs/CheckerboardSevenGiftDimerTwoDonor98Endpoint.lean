import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorAngleBound
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorRadial
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonor98RawArithmetic

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem twoDonor98RawCertificate_nonneg (k : ℕ) (hk : k ≤ 16) :
    0 ≤ twoDonor98RawCertificate k := by
  interval_cases k <;> decide +kernel

/-- The original independent Gaussian tensors at the manuscript
endpoint `(7,98,2)` satisfy the inverse eight-thirds bound. -/
theorem twoDonor98DimerNative_inverse_endpoint :
    (∫⁻ z : TwoDonorDimerNativeDraw 7 98,
      ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ))) ∂twoDonorDimerNativeLaw 7 98) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (0, 1))) 2 : ℝ) := by
  refine twoDonorDimerNative_inverse_le_of_angle (by decide : 0 < 7) (by decide : 2 ≤ 98)
    (u := twoDonorDimerSevenRowCutoffUpper 98 25 (42 / 100) twoDonor98RawCertificate)
    (by decide +kernel) (by decide +kernel) ?_ twoDonor98RawCertificate_cube_check
  exact twoDonorDimerSevenRow_inverse_le_of_table (by decide : 25 < 98) (by decide) (by decide)
    (42 / 100) (by norm_num) twoDonor98RawCertificate twoDonor98RawCertificate_eq_moment
    twoDonor98RawCertificate_nonneg

theorem twoDonor98Dimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (0, 1))) 2 = 10467089 / 10 ^ 7 := by
  decide +kernel

#print axioms twoDonor98DimerNative_inverse_endpoint
#print axioms twoDonor98Dimer_endpoint_value

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
