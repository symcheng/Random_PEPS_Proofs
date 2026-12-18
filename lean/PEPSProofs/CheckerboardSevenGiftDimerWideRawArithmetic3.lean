import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftDimerRawCertificate_evaluation_3 (k : ℕ) (hl : 15 ≤ k) (hu : k < 16) :
    wideSingleGiftDimerRawCertificate k = wideSingleGiftDimerVerifiedRawMoment k := by
  have hk : k = 15 := by omega
  subst k
  decide +kernel

#print axioms wideSingleGiftDimerRawCertificate_evaluation_3

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
