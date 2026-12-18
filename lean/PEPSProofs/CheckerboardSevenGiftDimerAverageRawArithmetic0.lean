import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerRawCertificate_evaluation_0 (k : ℕ) (hu : k < 11) :
    singleGiftDimerRawCertificate k = singleGiftDimerVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms singleGiftDimerRawCertificate_evaluation_0

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
