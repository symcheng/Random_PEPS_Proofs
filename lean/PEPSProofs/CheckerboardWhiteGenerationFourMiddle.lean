import PEPSProofs.CheckerboardWhiteGenerationFourLayouts

/-! Kernel checks of new projected fourth-row patterns. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_3 (block : Fin 2) :
    checkedWhiteFourChunk 0 [0,5] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_4 (block : Fin 2) :
    checkedWhiteFourChunk 0 [1,3,4] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_0_5 (block : Fin 2) :
    checkedWhiteFourChunk 0 [2,6] block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
