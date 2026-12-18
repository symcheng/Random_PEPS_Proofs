import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftDimerRawCertificate_evaluation_0 (k : ℕ) (hu : k < 11) :
    narrowSingleGiftDimerRawCertificate k = narrowSingleGiftDimerVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms narrowSingleGiftDimerRawCertificate_evaluation_0

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
