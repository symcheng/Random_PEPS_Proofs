import PEPSProofs.CheckerboardWhiteGenerationMidLayouts

/-! Kernel checks of selected mid-row patterns and their deletion masks. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteMid_threeArm_chunks2 (index : Fin 6) (block : Fin 2) :
    checkedWhiteMidIndexChunk 0 (index.val + 12) block = true := by
  fin_cases index <;> fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
