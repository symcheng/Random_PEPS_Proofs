import PEPSProofs.ReadoutWickEightSixCachedOrbitBasic

/-! Kernel checks for one shard of the cached orbit lists. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem wickEightSixCachedOrbitBatch05 : wickEightSixCachedOrbitCheckBatch 5 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch06 : wickEightSixCachedOrbitCheckBatch 6 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch07 : wickEightSixCachedOrbitCheckBatch 7 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch08 : wickEightSixCachedOrbitCheckBatch 8 = true := by
  decide +kernel

theorem wickEightSixCachedOrbitBatch09 : wickEightSixCachedOrbitCheckBatch 9 = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn
