import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftDimerRawCertificate_evaluation_1 (k : ℕ) (hl : 11 ≤ k) (hu : k < 14) :
    narrowSingleGiftDimerRawCertificate k = narrowSingleGiftDimerVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms narrowSingleGiftDimerRawCertificate_evaluation_1

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
