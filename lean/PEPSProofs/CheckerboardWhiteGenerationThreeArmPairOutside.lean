import PEPSProofs.CheckerboardWhiteGenerationPairLayouts

/-! The three-arm layout whose other old white site is outside the
visible neighborhood. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem outsideThreeArmPair_checked (block : Fin 8) :
    checkedPairLayoutChunk 0 7 block = true := by
  fin_cases block <;> decide +kernel

/-- The invisible spectator in the three-arm geometry also obeys the
two-point bound, for all 128 deletion masks. -/
theorem whitePair_threeArm_outside_le (deleted : ℕ) (hd : deleted < whitePairDeletionCount 0 7) :
    ∃ cost, generationWhitePairPrice 0 7 deleted = some cost ∧ cost ≤ 5504268740474 :=
  pairLayoutBound_of_chunks 0 7 deleted (by decide) hd outsideThreeArmPair_checked

end PEPSProofs.CheckerboardWhiteGeneration
