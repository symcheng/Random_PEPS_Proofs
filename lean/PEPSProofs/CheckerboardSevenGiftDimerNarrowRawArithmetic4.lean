import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftDimerRawCertificate_evaluation_4 (k : ℕ) (hl : 16 ≤ k) (hu : k < 17) :
    narrowSingleGiftDimerRawCertificate k = narrowSingleGiftDimerVerifiedRawMoment k := by
  have hk : k = 16 := by omega
  subst k
  decide +kernel

#print axioms narrowSingleGiftDimerRawCertificate_evaluation_4

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
