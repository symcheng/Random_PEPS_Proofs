import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic0
import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic1
import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic2
import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic3
import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic4

import PEPSProofs.CheckerboardSevenGiftDimerSharpTaylor

open MeasureTheory
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem narrowSingleGiftDimerRawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    narrowSingleGiftDimerRawCertificate k = narrowSingleGiftDimerVerifiedRawMoment k := by
  by_cases h₀ : k < 11
  · exact narrowSingleGiftDimerRawCertificate_evaluation_0 k h₀
  by_cases h₁ : k < 14
  · exact narrowSingleGiftDimerRawCertificate_evaluation_1 k (by omega) h₁
  by_cases h₂ : k < 15
  · exact narrowSingleGiftDimerRawCertificate_evaluation_2 k (by omega) h₂
  by_cases h₃ : k < 16
  · exact narrowSingleGiftDimerRawCertificate_evaluation_3 k (by omega) h₃
  exact narrowSingleGiftDimerRawCertificate_evaluation_4 k (by omega) (by omega)

/-- The rational table through degree sixteen is exactly the
uncentered moment table of the native compressed Gaussian angle. -/
theorem narrowSingleGiftDimerRawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    narrowSingleGiftDimerRawCertificate k = singleGiftDimerColumnRawMoment 14 k := by
  rw [narrowSingleGiftDimerRawCertificate_evaluation k hk, narrowSingleGiftDimerVerifiedRawMoment,
    narrowSingleGiftDimerCertifiedBellTable_eq k hk,
    dimerFastCachedBellTable_eq (D := 7) (b := 14) (K := 2) (c := 7)
      (by decide) (by decide) (by decide) (by decide), singleGiftDimerColumnRawMoment]

/-- The original independent Gaussian dimer with a single gift at
`(49,14,1)` satisfies the manuscript's endpoint. -/
theorem narrowSingleGiftDimerNative_inverse_endpoint :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw 14,
      ENNReal.ofReal (singleGiftDimerColumnNativeReadout z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerColumnNativeLaw 14) ≤
        ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (1, 0))) 1 : ℝ) := by
  exact singleGiftDimerColumnNative_inverse_endpoint_sharp_of_table (by decide) narrowSingleGiftDimerRawCertificate
    narrowSingleGiftDimerRawCertificate_eq_moment (by decide +kernel) narrowSingleGiftDimerRawCertificate_cube_check

theorem narrowSingleGiftDimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (1, 0))) 1 = 10651700 / 10 ^ 7 := by
  decide +kernel

#print axioms narrowSingleGiftDimer_endpoint_value
#print axioms narrowSingleGiftDimerNative_inverse_endpoint

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
