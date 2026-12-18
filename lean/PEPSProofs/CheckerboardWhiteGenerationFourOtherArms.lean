import PEPSProofs.CheckerboardWhiteGenerationFourLayouts

/-! Kernel checks of new projected fourth-row patterns. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_1_0 (block : Fin 2) :
    checkedWhiteFourChunk 1 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_1_1 (block : Fin 2) :
    checkedWhiteFourChunk 1 [0,1,3] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_1_2 (block : Fin 2) :
    checkedWhiteFourChunk 1 [0,3] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_1_3 (block : Fin 2) :
    checkedWhiteFourChunk 1 [1,3,4] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_2_0 (block : Fin 2) :
    checkedWhiteFourChunk 2 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_2_1 (block : Fin 2) :
    checkedWhiteFourChunk 2 [0,4] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_2_2 (block : Fin 2) :
    checkedWhiteFourChunk 2 [1,3] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_2_3 (block : Fin 2) :
    checkedWhiteFourChunk 2 [2,5] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_2_4 (block : Fin 2) :
    checkedWhiteFourChunk 2 [3,4,5] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_3_0 (block : Fin 2) :
    checkedWhiteFourChunk 3 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_4_0 (block : Fin 2) :
    checkedWhiteFourChunk 4 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_4_1 (block : Fin 2) :
    checkedWhiteFourChunk 4 [0,1,3] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_4_2 (block : Fin 2) :
    checkedWhiteFourChunk 4 [0,3] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_4_3 (block : Fin 2) :
    checkedWhiteFourChunk 4 [1,3,4] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_5_0 (block : Fin 2) :
    checkedWhiteFourChunk 5 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_5_1 (block : Fin 2) :
    checkedWhiteFourChunk 5 [0,4] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_5_2 (block : Fin 2) :
    checkedWhiteFourChunk 5 [1,3] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_5_3 (block : Fin 2) :
    checkedWhiteFourChunk 5 [2,5] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_5_4 (block : Fin 2) :
    checkedWhiteFourChunk 5 [3,4,5] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_6_0 (block : Fin 2) :
    checkedWhiteFourChunk 6 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteFourChunks_7_0 (block : Fin 2) :
    checkedWhiteFourChunk 7 [0,1,2] block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
