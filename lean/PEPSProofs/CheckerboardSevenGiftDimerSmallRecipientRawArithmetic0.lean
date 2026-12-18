import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawArithmetic

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem smallRecipientRawCertificate_evaluation_0 (k : ℕ) (hu : k < 11) :
    smallRecipientRawCertificate k = smallRecipientVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms smallRecipientRawCertificate_evaluation_0

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
