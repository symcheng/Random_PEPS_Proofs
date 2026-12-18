import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic0
import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic1
import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic2
import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic3
import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic4

import PEPSProofs.CheckerboardSevenGiftDimerColumns

open MeasureTheory
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem wideSingleGiftDimerRawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    wideSingleGiftDimerRawCertificate k = wideSingleGiftDimerVerifiedRawMoment k := by
  by_cases h₀ : k < 11
  · exact wideSingleGiftDimerRawCertificate_evaluation_0 k h₀
  by_cases h₁ : k < 14
  · exact wideSingleGiftDimerRawCertificate_evaluation_1 k (by omega) h₁
  by_cases h₂ : k < 15
  · exact wideSingleGiftDimerRawCertificate_evaluation_2 k (by omega) h₂
  by_cases h₃ : k < 16
  · exact wideSingleGiftDimerRawCertificate_evaluation_3 k (by omega) h₃
  exact wideSingleGiftDimerRawCertificate_evaluation_4 k (by omega) (by omega)

/-- The rational table through degree sixteen is exactly the
uncentered moment table of the native compressed Gaussian angle. -/
theorem wideSingleGiftDimerRawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    wideSingleGiftDimerRawCertificate k = singleGiftDimerColumnRawMoment 686 k := by
  rw [wideSingleGiftDimerRawCertificate_evaluation k hk, wideSingleGiftDimerVerifiedRawMoment,
    wideSingleGiftDimerCertifiedBellTable_eq k hk,
    dimerFastCachedBellTable_eq (D := 7) (b := 686) (K := 2) (c := 7)
      (by decide) (by decide) (by decide) (by decide), singleGiftDimerColumnRawMoment]

/-- The original independent Gaussian dimer with a single gift at
`(49,686,1)` satisfies the manuscript's endpoint. -/
theorem wideSingleGiftDimerNative_inverse_endpoint :
    (∫⁻ z : SingleGiftDimerColumnNativeDraw 686,
      ENNReal.ofReal (singleGiftDimerColumnNativeReadout z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerColumnNativeLaw 686) ≤
        ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (1, 2))) 1 : ℝ) := by
  exact singleGiftDimerColumnNative_inverse_endpoint_of_table (by decide) wideSingleGiftDimerRawCertificate
    wideSingleGiftDimerRawCertificate_eq_moment (by decide +kernel) wideSingleGiftDimerRawCertificate_cube_check

theorem wideSingleGiftDimer_endpoint_value :
    checkerboardSevenInverseEndpoint (.inr (.inr (1, 2))) 1 = 10097146 / 10 ^ 7 := by
  decide +kernel

#print axioms wideSingleGiftDimer_endpoint_value
#print axioms wideSingleGiftDimerNative_inverse_endpoint

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
