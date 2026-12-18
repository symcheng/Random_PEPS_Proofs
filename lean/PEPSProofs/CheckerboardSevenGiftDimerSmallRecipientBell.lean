import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificate

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- Change the cycle weights from forty-nine Gaussian rows to seven.
A reduced key omits exactly `k - key.sum` fixed points. -/
def smallRecipientBellRows (k : ℕ) : List (List ℕ × ℚ) :=
  (singleGiftDimerBellCertificateRows k).map fun r ↦
    (r.1, r.2 / (7 : ℚ) ^ (k - r.1.sum + r.1.length))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem smallRecipientBellStep_early (k : ℕ) (hk : k < 9) :
    dimerFastBellStep 7 k smallRecipientBellRows = smallRecipientBellRows (k + 1) := by
  interval_cases k <;> decide_cbv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 20000000 in
private theorem smallRecipientBellStep_late (k : ℕ) (hl : 9 ≤ k) (hu : k < 16) :
    dimerFastBellStep 7 k smallRecipientBellRows = smallRecipientBellRows (k + 1) := by
  interval_cases k <;> decide_cbv

theorem smallRecipientBellRows_eq (k : ℕ) (hk : k ≤ 16) :
    dimerFastBellRows 7 k = smallRecipientBellRows k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [dimerFastBellRows]; decide +kernel
    | succ k =>
      rw [dimerFastBellRows_eq_step_of 7 k smallRecipientBellRows]
      · by_cases h : k < 9
        · exact smallRecipientBellStep_early k h
        · exact smallRecipientBellStep_late k (by omega) (by omega)
      · intro j hj
        exact ih j (by omega) (by omega)

#print axioms smallRecipientBellRows_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
