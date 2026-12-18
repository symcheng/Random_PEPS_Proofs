import PEPSProofs.CheckerboardWhiteGenerationFourLayouts

/-! Kernel checks of new projected fourth-row patterns. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_6 (block : Fin 2) :
    checkedWhiteFourChunk 0 [3,4,5] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_7 (block : Fin 2) :
    checkedWhiteFourChunk 0 [3,5] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_8 (block : Fin 2) :
    checkedWhiteFourChunk 0 [4,5,6] block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
