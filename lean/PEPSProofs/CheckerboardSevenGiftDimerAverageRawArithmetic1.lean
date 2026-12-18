import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerRawCertificate_evaluation_1 (k : ℕ) (hl : 11 ≤ k) (hu : k < 14) :
    singleGiftDimerRawCertificate k = singleGiftDimerVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms singleGiftDimerRawCertificate_evaluation_1

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
