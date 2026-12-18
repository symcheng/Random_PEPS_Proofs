import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch35 : wickEightSixCachedOrbitCheckBatch 35 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch36 : wickEightSixCachedOrbitCheckBatch 36 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
