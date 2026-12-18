import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBounds

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (inverseTaylorCoeff)
open PEPSProofs.ReadoutBorn.EightDimerCertificate (sqrtUpper)

/-- The exchanged-end bound times the additional ratio of radial
factors from retaining the second donated leg. -/
def twoDonorDimerSevenRowInverseQ (b p : ℕ) : ℚ :=
  integerInverseRadialQ 98 p / integerInverseRadialQ 196 p * sevenRowDimerInverseQ b p

def twoDonorDimerSevenRowCutoffTail (b p : ℕ) (d : ℚ) (raw : ℕ → ℚ) (k : ℕ) : ℚ :=
  (d ^ k)⁻¹ * singleGiftDimerCenteredMoment raw 8 +
    sqrtUpper (singleGiftDimerCenteredMoment raw 16 * (d ^ (p - 2 * k) * twoDonorDimerSevenRowInverseQ b p))

def twoDonorDimerSevenRowCutoffUpper (b p : ℕ) (d : ℚ) (raw : ℕ → ℚ) : ℚ :=
  ((List.range 8).map fun j ↦ inverseTaylorCoeff (8 / 3) j * singleGiftDimerCenteredMoment raw j).sum +
    (4 / 5 : ℚ) * (twoDonorDimerSevenRowCutoffTail b p d raw 3 + 8 * twoDonorDimerSevenRowCutoffTail b p d raw 2 +
      36 * twoDonorDimerSevenRowCutoffTail b p d raw 1)

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
