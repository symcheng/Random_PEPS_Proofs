import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificate

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_0 :
    dimerFastBellStep 49 0 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 1 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_1 :
    dimerFastBellStep 49 1 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 2 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_2 :
    dimerFastBellStep 49 2 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 3 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_3 :
    dimerFastBellStep 49 3 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 4 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_4 :
    dimerFastBellStep 49 4 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 5 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_5 :
    dimerFastBellStep 49 5 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 6 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_6 :
    dimerFastBellStep 49 6 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 7 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_7 :
    dimerFastBellStep 49 7 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 8 := by
  decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem step_8 :
    dimerFastBellStep 49 8 singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows 9 := by
  decide_cbv

theorem singleGiftDimerBellCertificate_step_Early (k : ℕ) (hu : k < 9) :
    dimerFastBellStep 49 k singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows (k+1) := by
  interval_cases k
  · exact step_0
  · exact step_1
  · exact step_2
  · exact step_3
  · exact step_4
  · exact step_5
  · exact step_6
  · exact step_7
  · exact step_8

#print axioms singleGiftDimerBellCertificate_step_Early

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
