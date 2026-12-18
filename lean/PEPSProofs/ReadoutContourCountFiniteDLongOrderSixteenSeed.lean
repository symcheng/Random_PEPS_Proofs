import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenCountCheck
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenShard0
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenShard1
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenShard2
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenShard3

/-! The checked order-sixteen seeded rate on the actual suffix automaton. -/

namespace PEPSProofs.ReadoutBorn.OrderSixteenRate

open LongRateCertificate

/-- The sixteen-return transition data and the exact finite seed
certify the long-word rate 67347/25000. -/
theorem orderSixteen_checkedSeed :
    baseData.checkSeed 22 (fun k s ↦ seedRows k (project s))
      (fun s ↦ seedWeight (project s)) 67347 25000 = true := by
  have hRaw : checkedSpan compactRawRowCheck 0 rawStates = true :=
    checkedSpan_join _ 0 131216 131216
      (checkedSpan_join _ 0 65608 65608 Shard0.rawSpan Shard1.rawSpan)
      (checkedSpan_join _ 131216 65608 65608 Shard2.rawSpan Shard3.rawSpan)
  exact orderSixteen_checkedSeed_of_spans (rawSpan_of_compact hRaw) quotientRowsChecked

end PEPSProofs.ReadoutBorn.OrderSixteenRate
