import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysStageData3
import PEPSProofs.ReadoutWickEightJucysStageData4

/-! Check every permutation for stage 4 of the packed row recurrence. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wickEightJucysStageChecks4 (b : Fin 64) :
    wickEightJucysPackedCheckBatch
      (wickEightJucysPackedTransitionCheck wickEightJucysStageTable3 wickEightJucysStageTable4 4) b.val = true := by
  fin_cases b <;> decide +kernel

end PEPSProofs.ReadoutBorn
