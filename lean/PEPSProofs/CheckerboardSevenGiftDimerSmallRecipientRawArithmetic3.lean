import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem smallRecipientRawCertificate_evaluation_3 (k : ℕ) (hl : 15 ≤ k) (hu : k < 16) :
    smallRecipientRawCertificate k = smallRecipientVerifiedRawMoment k := by
  interval_cases k
  decide +kernel

#print axioms smallRecipientRawCertificate_evaluation_3

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
