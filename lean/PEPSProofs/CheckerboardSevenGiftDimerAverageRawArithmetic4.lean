import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerRawCertificate_evaluation_4 (k : ℕ) (hl : 16 ≤ k) (hu : k < 17) :
    singleGiftDimerRawCertificate k = singleGiftDimerVerifiedRawMoment k := by
  have hk : k = 16 := by omega
  subst k
  decide +kernel

#print axioms singleGiftDimerRawCertificate_evaluation_4

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
