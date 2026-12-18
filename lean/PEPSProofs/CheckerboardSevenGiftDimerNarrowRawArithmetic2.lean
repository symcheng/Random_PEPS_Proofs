import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSingleGiftDimerRawCertificate_evaluation_2 (k : ℕ) (hl : 14 ≤ k) (hu : k < 15) :
    narrowSingleGiftDimerRawCertificate k = narrowSingleGiftDimerVerifiedRawMoment k := by
  have hk : k = 14 := by omega
  subst k
  decide +kernel

#print axioms narrowSingleGiftDimerRawCertificate_evaluation_2

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
