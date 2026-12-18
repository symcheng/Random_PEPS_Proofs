import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftDimerRawCertificate_evaluation_3 (k : ℕ) (hl : 15 ≤ k) (hu : k < 16) :
    narrowSingleGiftDimerRawCertificate k = narrowSingleGiftDimerVerifiedRawMoment k := by
  have hk : k = 15 := by omega
  subst k
  decide +kernel

#print axioms narrowSingleGiftDimerRawCertificate_evaluation_3

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
