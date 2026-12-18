import PEPSProofs.CheckerboardWhiteGenerationMidLayouts

/-! Kernel checks of selected mid-row patterns and their deletion masks. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteMid_oppositeTwoArm_5_chunks (index : Fin 10) (block : Fin 2) :
    checkedWhiteMidIndexChunk 5 index block = true := by
  fin_cases index <;> fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
