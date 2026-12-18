import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic0
import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic1
import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic2
import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic3
import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic4

open MeasureTheory
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem singleGiftDimerRawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    singleGiftDimerRawCertificate k = singleGiftDimerVerifiedRawMoment k := by
  by_cases h₀ : k < 11
  · exact singleGiftDimerRawCertificate_evaluation_0 k h₀
  by_cases h₁ : k < 14
  · exact singleGiftDimerRawCertificate_evaluation_1 k (by omega) h₁
  by_cases h₂ : k < 15
  · exact singleGiftDimerRawCertificate_evaluation_2 k (by omega) h₂
  by_cases h₃ : k < 16
  · exact singleGiftDimerRawCertificate_evaluation_3 k (by omega) h₃
  exact singleGiftDimerRawCertificate_evaluation_4 k (by omega) (by omega)

/-- The rational table through degree sixteen is exactly the
uncentered moment table of the native compressed Gaussian angle. -/
theorem singleGiftDimerRawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    singleGiftDimerRawCertificate k = singleGiftDimerRawMoment k := by
  rw [singleGiftDimerRawCertificate_evaluation k hk, singleGiftDimerVerifiedRawMoment,
    singleGiftDimerCertifiedBellTable_eq k hk,
    dimerFastCachedBellTable_eq (D := 7) (b := 98) (K := 2) (c := 7)
      (by decide) (by decide) (by decide) (by decide), singleGiftDimerRawMoment]

/-- The original independent Gaussian dimer with a single gift at
`(49,98,1)` satisfies the manuscript's endpoint. -/
theorem singleGiftDimerNative_inverse_endpoint :
    (∫⁻ z : SingleGiftDimerNativeDraw,
      ENNReal.ofReal (singleGiftDimerNativeReadout z ^ (-(8 / 3 : ℝ))) ∂singleGiftDimerNativeLaw) ≤
        ENNReal.ofReal (checkerboardSevenInverseEndpoint (.inr (.inr (1, 1))) 1 : ℝ) := by
  exact singleGiftDimerNative_inverse_endpoint_of_table singleGiftDimerRawCertificate
    singleGiftDimerRawCertificate_eq_moment singleGiftDimerRawCertificate_cube_check

#print axioms singleGiftDimerNative_inverse_endpoint

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
