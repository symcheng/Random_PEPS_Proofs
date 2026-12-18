import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch25 : wickEightSixCachedOrbitCheckBatch 25 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch26 : wickEightSixCachedOrbitCheckBatch 26 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch27 : wickEightSixCachedOrbitCheckBatch 27 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch28 : wickEightSixCachedOrbitCheckBatch 28 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch29 : wickEightSixCachedOrbitCheckBatch 29 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
