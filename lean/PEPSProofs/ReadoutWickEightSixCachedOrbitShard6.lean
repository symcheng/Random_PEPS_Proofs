import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch30 : wickEightSixCachedOrbitCheckBatch 30 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch31 : wickEightSixCachedOrbitCheckBatch 31 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch32 : wickEightSixCachedOrbitCheckBatch 32 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch33 : wickEightSixCachedOrbitCheckBatch 33 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch34 : wickEightSixCachedOrbitCheckBatch 34 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
