import PEPSProofs.CheckerboardWhiteGenerationPairLayouts

/-! The diagonal spectators of the three-arm, two-white-endpoint layout. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem northeastThreeArmPair_checked (block : Fin 8) :
    checkedPairLayoutChunk 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem northwestThreeArmPair_checked (block : Fin 8) :
    checkedPairLayoutChunk 0 4 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem southwestThreeArmPair_checked (block : Fin 8) :
    checkedPairLayoutChunk 0 6 block = true := by
  fin_cases block <;> decide +kernel

/-- All four diagonal distance-two spectators obey the two-point bound,
including the southeast configuration attaining it. -/
theorem whitePair_threeArm_diagonal_le (spectator deleted : ℕ)
    (hs : spectator = 1 ∨ spectator = 2 ∨ spectator = 4 ∨ spectator = 6)
    (hd : deleted < whitePairDeletionCount 0 spectator) :
    ∃ cost, generationWhitePairPrice 0 spectator deleted = some cost ∧ cost ≤ 5504268740474 := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact pairLayoutBound_of_chunks 0 1 deleted (by decide) hd northeastThreeArmPair_checked
  · have hCount : whitePairDeletionCount 0 2 = 64 := by decide
    exact threeArmWhitePair_le deleted (hCount ▸ hd)
  · exact pairLayoutBound_of_chunks 0 4 deleted (by decide) hd northwestThreeArmPair_checked
  · exact pairLayoutBound_of_chunks 0 6 deleted (by decide) hd southwestThreeArmPair_checked

end PEPSProofs.CheckerboardWhiteGeneration
