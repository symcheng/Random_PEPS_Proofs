import PEPSProofs.CheckerboardWhiteGenerationFourLayouts

/-! Kernel checks of new projected fourth-row patterns. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_0 (block : Fin 2) :
    checkedWhiteFourChunk 0 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_1 (block : Fin 2) :
    checkedWhiteFourChunk 0 [0,1,3] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_2 (block : Fin 2) :
    checkedWhiteFourChunk 0 [0,3] block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
