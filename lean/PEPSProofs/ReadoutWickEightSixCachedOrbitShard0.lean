import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch00 : wickEightSixCachedOrbitCheckBatch 0 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch01 : wickEightSixCachedOrbitCheckBatch 1 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch02 : wickEightSixCachedOrbitCheckBatch 2 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch03 : wickEightSixCachedOrbitCheckBatch 3 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch04 : wickEightSixCachedOrbitCheckBatch 4 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
