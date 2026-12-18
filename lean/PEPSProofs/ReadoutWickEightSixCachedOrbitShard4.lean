import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch20 : wickEightSixCachedOrbitCheckBatch 20 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch21 : wickEightSixCachedOrbitCheckBatch 21 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch22 : wickEightSixCachedOrbitCheckBatch 22 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch23 : wickEightSixCachedOrbitCheckBatch 23 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch24 : wickEightSixCachedOrbitCheckBatch 24 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
