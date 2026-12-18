import PEPSProofs.CheckerboardWhiteGenerationThreeTriangle

/-! Kernel evaluation of the triangle sector of the third white generation row. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_0_3_4 (block : Fin 2) :
    checkedWhiteTriangleChunk 0 3 4 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_0_4_5 (block : Fin 2) :
    checkedWhiteTriangleChunk 0 4 5 block = true := by
  fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteTriangleChunks_0_5_6 (block : Fin 2) :
    checkedWhiteTriangleChunk 0 5 6 block = true := by
  fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
