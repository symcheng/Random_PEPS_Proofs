import PEPSProofs.CheckerboardSevenGiftDimerAverageRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleGiftDimerRawCertificate_evaluation_2 (k : ℕ) (hl : 14 ≤ k) (hu : k < 15) :
    singleGiftDimerRawCertificate k = singleGiftDimerVerifiedRawMoment k := by
  have hk : k = 14 := by omega
  subst k
  decide +kernel

#print axioms singleGiftDimerRawCertificate_evaluation_2

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
