import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch10 : wickEightSixCachedOrbitCheckBatch 10 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch11 : wickEightSixCachedOrbitCheckBatch 11 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch12 : wickEightSixCachedOrbitCheckBatch 12 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch13 : wickEightSixCachedOrbitCheckBatch 13 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch14 : wickEightSixCachedOrbitCheckBatch 14 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
