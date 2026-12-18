import PEPSProofs.CheckerboardSixBellEmit

/-! Verify each Bell update separately. The 24th step reuses the
same weights as all preceding steps, without expanding compositions. -/

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 30000 in
def sixBellArray : Array (List (List ℕ × ℚ)) := sixBellData% 24

def sixBellRows (k : ℕ) : List (List ℕ × ℚ) := sixBellArray[k]?.getD []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem sixBell_early (k : ℕ) (hk : k < 16) :
    dimerFastBellStep 6 k sixBellRows = sixBellRows (k + 1) := by
  rw [← dimerKernelBellStep_eq]
  interval_cases k <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem sixBell_middle (k : ℕ) (hl : 16 ≤ k) (hk : k < 21) :
    dimerFastBellStep 6 k sixBellRows = sixBellRows (k + 1) := by
  rw [← dimerKernelBellStep_eq]
  interval_cases k <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem sixBell_late (k : ℕ) (hl : 21 ≤ k) (hk : k < 24) :
    dimerFastBellStep 6 k sixBellRows = sixBellRows (k + 1) := by
  rw [← dimerKernelBellStep_eq]
  interval_cases k <;> decide +kernel

theorem sixBellRows_eq (k : ℕ) (hk : k ≤ 24) :
    dimerFastBellRows 6 k = sixBellRows k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [dimerFastBellRows]; decide +kernel
    | succ k =>
      rw [dimerFastBellRows_eq_step_of 6 k sixBellRows]
      · by_cases h : k < 16
        · exact sixBell_early k h
        by_cases h' : k < 21
        · exact sixBell_middle k (by omega) h'
        exact sixBell_late k (by omega) (by omega)
      · intro j hj
        exact ih j (by omega) (by omega)

end PEPSProofs.ReadoutBorn
