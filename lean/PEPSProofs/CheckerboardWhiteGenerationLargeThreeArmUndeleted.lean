import PEPSProofs.CheckerboardWhiteGenerationLarge

/-! The three-arm layout at the large row with all outer sites surviving. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteLarge_threeArm_undeleted_chunks (block : Fin 8) :
    checkedLargeRadixChunk 0 2 block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
