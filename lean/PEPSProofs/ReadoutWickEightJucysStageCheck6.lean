import PEPSProofs.ReadoutWickEightJucysDomain
import PEPSProofs.ReadoutWickEightJucysStageData5
import PEPSProofs.ReadoutWickEightJucysStageData6

/-! Check every permutation for stage 6 of the packed row recurrence. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wickEightJucysStageChecks6 (b : Fin 64) :
    wickEightJucysPackedCheckBatch
      (wickEightJucysPackedTransitionCheck wickEightJucysStageTable5 wickEightJucysStageTable6 6) b.val = true := by
  fin_cases b <;> decide +kernel

end PEPSProofs.ReadoutBorn
