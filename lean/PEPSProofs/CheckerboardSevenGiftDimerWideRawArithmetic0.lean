import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftDimerRawCertificate_evaluation_0 (k : ℕ) (hu : k < 11) :
    wideSingleGiftDimerRawCertificate k = wideSingleGiftDimerVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms wideSingleGiftDimerRawCertificate_evaluation_0

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
