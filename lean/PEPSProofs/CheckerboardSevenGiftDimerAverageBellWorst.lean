import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificate

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
theorem singleGiftDimerBellCertificate_step_15 :
    dimerFastBellStep 49 15 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 16 := by
  decide_cbv

#print axioms singleGiftDimerBellCertificate_step_15

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
