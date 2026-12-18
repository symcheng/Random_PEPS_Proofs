import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch15 : wickEightSixCachedOrbitCheckBatch 15 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch16 : wickEightSixCachedOrbitCheckBatch 16 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch17 : wickEightSixCachedOrbitCheckBatch 17 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch18 : wickEightSixCachedOrbitCheckBatch 18 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch19 : wickEightSixCachedOrbitCheckBatch 19 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
