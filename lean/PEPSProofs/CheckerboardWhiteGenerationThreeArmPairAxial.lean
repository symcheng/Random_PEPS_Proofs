import PEPSProofs.CheckerboardWhiteGenerationPairLayouts

/-! The axial spectators of the three-arm, two-white-endpoint layout. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem eastThreeArmPair_checked (block : Fin 8) :
    checkedPairLayoutChunk 0 0 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem northThreeArmPair_checked (block : Fin 8) :
    checkedPairLayoutChunk 0 3 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem westThreeArmPair_checked (block : Fin 8) :
    checkedPairLayoutChunk 0 5 block = true := by
  fin_cases block <;> decide +kernel

/-- All three axial distance-two spectators obey the two-point bound,
for every outer deletion mask in the three-arm geometry. -/
theorem whitePair_threeArm_axial_le (spectator deleted : ℕ) (hs : spectator = 0 ∨ spectator = 3 ∨ spectator = 5)
    (hd : deleted < whitePairDeletionCount 0 spectator) :
    ∃ cost, generationWhitePairPrice 0 spectator deleted = some cost ∧ cost ≤ 5504268740474 := by
  refine pairLayoutBound_of_chunks 0 spectator deleted ?_ hd ?_
  · rcases hs with rfl | rfl | rfl <;> decide +kernel
  · rcases hs with rfl | rfl | rfl
    · exact eastThreeArmPair_checked
    · exact northThreeArmPair_checked
    · exact westThreeArmPair_checked

end PEPSProofs.CheckerboardWhiteGeneration
