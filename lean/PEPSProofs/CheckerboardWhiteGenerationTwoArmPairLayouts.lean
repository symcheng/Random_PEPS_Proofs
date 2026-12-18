import PEPSProofs.CheckerboardWhiteGenerationPairLayouts

/-! The four two-arm geometries in the two-white-endpoint certificate.
The separate lemmas keep kernel evaluation local to a single geometry. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem adjacentTwoArm13_checked (spectator block : Fin 8) :
    checkedPairLayoutChunk 1 spectator.val block = true := by
  fin_cases spectator <;> fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem oppositeTwoArm13_checked (spectator block : Fin 8) :
    checkedPairLayoutChunk 2 spectator.val block = true := by
  fin_cases spectator <;> fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem adjacentTwoArm20_checked (spectator block : Fin 8) :
    checkedPairLayoutChunk 4 spectator.val block = true := by
  fin_cases spectator <;> fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem oppositeTwoArm20_checked (spectator block : Fin 8) :
    checkedPairLayoutChunk 5 spectator.val block = true := by
  fin_cases spectator <;> fin_cases block <;> decide +kernel

/-- All two-arm layouts satisfy the printed two-point bound. Both
orientations are checked for each possible cut type of the center. -/
theorem whitePair_twoArm_layouts_le (c : Fin 8) (h : c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5)
    (spectator deleted : ℕ) (hs : spectator ≤ (generationOuterPositions c).length)
    (hd : deleted < whitePairDeletionCount c spectator) :
    ∃ cost, generationWhitePairPrice c spectator deleted = some cost ∧ cost ≤ 5504268740474 := by
  let i : Fin 8 := ⟨spectator, Nat.lt_succ_of_le (hs.trans (pairOuterLength_le c))⟩
  apply pairLayoutBound_of_chunks c spectator deleted hs hd
  rcases h with rfl | rfl | rfl | rfl
  · exact adjacentTwoArm13_checked i
  · exact oppositeTwoArm13_checked i
  · exact adjacentTwoArm20_checked i
  · exact oppositeTwoArm20_checked i

end PEPSProofs.CheckerboardWhiteGeneration
