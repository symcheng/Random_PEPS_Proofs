import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysStageData6
import PEPSProofs.ReadoutWickEightJucysStageData7

/-! Check every permutation for stage 7 of the packed row recurrence. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wickEightJucysStageChecks7 (b : Fin 64) :
    wickEightJucysPackedCheckBatch
      (wickEightJucysPackedTransitionCheck wickEightJucysStageTable6 wickEightJucysStageTable7 7) b.val = true := by
  fin_cases b <;> decide +kernel

end PEPSProofs.ReadoutBorn
