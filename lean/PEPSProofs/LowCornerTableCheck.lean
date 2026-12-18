import PEPSProofs.LowCornerTableTypes

/-! Finite comparisons for the two deletion branches. The kernel computes
the sums using exact rational arithmetic. Each leg multiset occurs once. -/

namespace PEPSProofs.LowCorner

set_option maxHeartbeats 40000000 in
theorem checkGrade_eq {D p t : ℕ} (dims : Pair D p) (ht : t ≤ 3) :
    checkGrade D p t = true := by
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

end PEPSProofs.LowCorner
