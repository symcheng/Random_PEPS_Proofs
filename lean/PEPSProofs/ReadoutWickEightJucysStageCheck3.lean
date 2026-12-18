import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysStageData2
import PEPSProofs.ReadoutWickEightJucysStageData3

/-! Check every permutation for stage 3 of the packed row recurrence. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wickEightJucysStageChecks3 (b : Fin 64) :
    wickEightJucysPackedCheckBatch
      (wickEightJucysPackedTransitionCheck wickEightJucysStageTable2 wickEightJucysStageTable3 3) b.val = true := by
  fin_cases b <;> decide +kernel

end PEPSProofs.ReadoutBorn
