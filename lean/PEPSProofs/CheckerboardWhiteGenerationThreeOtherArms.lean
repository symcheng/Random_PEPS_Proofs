import PEPSProofs.CheckerboardWhiteGenerationThreeTriangle

/-! Kernel evaluation of the triangle sector of the third white generation row. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_1_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 1 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_1_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 1 0 2 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_1_1_3 (block : Fin 2) :
    checkedWhiteTriangleChunk 1 1 3 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_1_3_4 (block : Fin 2) :
    checkedWhiteTriangleChunk 1 3 4 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_2_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 2 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_2_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 2 0 2 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_2_3_4 (block : Fin 2) :
    checkedWhiteTriangleChunk 2 3 4 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_2_4_5 (block : Fin 2) :
    checkedWhiteTriangleChunk 2 4 5 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_3_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 3 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_3_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 3 0 2 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_4_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 4 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_4_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 4 0 2 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_4_1_3 (block : Fin 2) :
    checkedWhiteTriangleChunk 4 1 3 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_4_3_4 (block : Fin 2) :
    checkedWhiteTriangleChunk 4 3 4 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_5_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 5 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_5_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 5 0 2 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_5_3_4 (block : Fin 2) :
    checkedWhiteTriangleChunk 5 3 4 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_5_4_5 (block : Fin 2) :
    checkedWhiteTriangleChunk 5 4 5 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_6_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 6 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_6_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 6 0 2 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_7_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 7 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_7_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 7 0 2 block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
