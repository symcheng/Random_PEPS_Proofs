import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftDimerRawCertificate_evaluation_4 (k : ℕ) (hl : 16 ≤ k) (hu : k < 17) :
    wideSingleGiftDimerRawCertificate k = wideSingleGiftDimerVerifiedRawMoment k := by
  have hk : k = 16 := by omega
  subst k
  decide +kernel

#print axioms wideSingleGiftDimerRawCertificate_evaluation_4

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
