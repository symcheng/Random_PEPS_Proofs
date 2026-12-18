import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificate

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_13 :
    dimerFastBellStep 49 13 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 14 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_14 :
    dimerFastBellStep 49 14 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 15 := by
  decide_cbv

theorem singleGiftDimerBellCertificate_step_Late (k : ℕ) (hl : 13 ≤ k) (hu : k < 15) :
    dimerFastBellStep 49 k singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows (k+1) := by
  interval_cases k
  · exact step_13
  · exact step_14

#print axioms singleGiftDimerBellCertificate_step_Late

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
