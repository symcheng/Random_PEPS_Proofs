import PEPSProofs.ReadoutDeletionEightShapeScore

/-! Kernel checks for one consecutive group of ternary windows. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem readoutEightWindowShard4 (batch : Fin 7) :
    readoutEightShapeCheckRange readoutEightWindowCheck (16384 + 512 * batch.val) 512 = true := by
  fin_cases batch <;> decide +kernel

end PEPSProofs.ReadoutBorn
