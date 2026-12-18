import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysStageData4
import PEPSProofs.ReadoutWickEightJucysStageData5

/-! Check every permutation for stage 5 of the packed row recurrence. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wickEightJucysStageChecks5 (b : Fin 64) :
    wickEightJucysPackedCheckBatch
      (wickEightJucysPackedTransitionCheck wickEightJucysStageTable4 wickEightJucysStageTable5 5) b.val = true := by
  fin_cases b <;> decide +kernel

end PEPSProofs.ReadoutBorn
