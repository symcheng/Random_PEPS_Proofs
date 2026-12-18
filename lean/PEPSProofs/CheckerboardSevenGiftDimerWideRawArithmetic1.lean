import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftDimerRawCertificate_evaluation_1 (k : ℕ) (hl : 11 ≤ k) (hu : k < 14) :
    wideSingleGiftDimerRawCertificate k = wideSingleGiftDimerVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms wideSingleGiftDimerRawCertificate_evaluation_1

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
