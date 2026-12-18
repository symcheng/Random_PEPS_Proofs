import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysStageData1
import PEPSProofs.ReadoutWickEightJucysStageData2

/-! Check every permutation for stage 2 of the packed row recurrence. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wickEightJucysStageChecks2 (b : Fin 64) :
    wickEightJucysPackedCheckBatch
      (wickEightJucysPackedTransitionCheck wickEightJucysStageTable1 wickEightJucysStageTable2 2) b.val = true := by
  fin_cases b <;> decide +kernel

end PEPSProofs.ReadoutBorn
