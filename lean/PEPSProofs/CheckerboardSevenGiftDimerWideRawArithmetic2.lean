import PEPSProofs.CheckerboardSevenGiftDimerWideRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wideSingleGiftDimerRawCertificate_evaluation_2 (k : ℕ) (hl : 14 ≤ k) (hu : k < 15) :
    wideSingleGiftDimerRawCertificate k = wideSingleGiftDimerVerifiedRawMoment k := by
  have hk : k = 14 := by omega
  subst k
  decide +kernel

#print axioms wideSingleGiftDimerRawCertificate_evaluation_2

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
