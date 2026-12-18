import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysBaseData
import PEPSProofs.ReadoutWickEightJucysStageData1

/-! Check every permutation for stage 1 of the packed row recurrence. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wickEightJucysStageChecks1 (b : Fin 64) :
    wickEightJucysPackedCheckBatch
      (wickEightJucysPackedTransitionCheck wickEightJucysBaseTable wickEightJucysStageTable1 1) b.val = true := by
  fin_cases b <;> decide +kernel

end PEPSProofs.ReadoutBorn
