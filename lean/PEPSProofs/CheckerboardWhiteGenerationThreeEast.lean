import PEPSProofs.CheckerboardWhiteGenerationThreeTriangle

/-! Kernel evaluation of the triangle sector of the third white generation row. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_0_0_1 (block : Fin 2) :
    checkedWhiteTriangleChunk 0 0 1 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_0_0_2 (block : Fin 2) :
    checkedWhiteTriangleChunk 0 0 2 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_0_1_3 (block : Fin 2) :
    checkedWhiteTriangleChunk 0 1 3 block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
