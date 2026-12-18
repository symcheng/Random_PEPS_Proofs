import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificate

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_9 :
    dimerFastBellStep 49 9 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 10 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_10 :
    dimerFastBellStep 49 10 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 11 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_11 :
    dimerFastBellStep 49 11 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 12 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_12 :
    dimerFastBellStep 49 12 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 13 := by
  decide_cbv

theorem singleGiftDimerBellCertificate_step_Middle (k : ℕ) (hl : 9 ≤ k) (hu : k < 13) :
    dimerFastBellStep 49 k singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows (k+1) := by
  interval_cases k
  · exact step_9
  · exact step_10
  · exact step_11
  · exact step_12

#print axioms singleGiftDimerBellCertificate_step_Middle

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
