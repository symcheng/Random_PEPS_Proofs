import PEPSProofs.CheckerboardWhiteGenerationMidLayouts

/-! Kernel checks of selected mid-row patterns and their deletion masks. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteMid_adjacentTwoArm_chunks (c : Fin 8) (hc : c = 1 ∨ c = 4)
    (index : Fin 10) (block : Fin 2) :
    checkedWhiteMidIndexChunk c index block = true := by
  rcases hc with rfl | rfl <;> fin_cases index <;> fin_cases block <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem whiteMid_oneArm_chunks (c : Fin 8) (hc : c = 3 ∨ c = 6 ∨ c = 7) (block : Fin 2) :
    checkedWhiteMidIndexChunk c 0 block = true := by
  rcases hc with rfl | rfl | rfl <;> fin_cases block <;> decide +kernel

end PEPSProofs.CheckerboardWhiteGeneration
