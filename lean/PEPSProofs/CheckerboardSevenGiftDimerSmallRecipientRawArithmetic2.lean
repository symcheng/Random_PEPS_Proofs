import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem smallRecipientRawCertificate_evaluation_2 (k : ℕ) (hl : 14 ≤ k) (hu : k < 15) :
    smallRecipientRawCertificate k = smallRecipientVerifiedRawMoment k := by
  interval_cases k
  decide +kernel

#print axioms smallRecipientRawCertificate_evaluation_2

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
