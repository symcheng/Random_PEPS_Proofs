import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenFastCheck
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenSeedRules

/-! A separate kernel-checking shard for the order-sixteen rate evidence. -/

namespace PEPSProofs.ReadoutBorn.OrderSixteenRate.Shard2

open LongRateCertificate

noncomputable section

private def raw (i : ℕ) : Bool := compactRawRowCheck (131216 + i)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
certify_rate_check raw on 65608 in chunks of 128 as rawChecked

theorem rawSpan : checkedSpan compactRawRowCheck 131216 65608 = true :=
  checkedSpan_shift compactRawRowCheck 131216 65608 rawChecked

end

end PEPSProofs.ReadoutBorn.OrderSixteenRate.Shard2
