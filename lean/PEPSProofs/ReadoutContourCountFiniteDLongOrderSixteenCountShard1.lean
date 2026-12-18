import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenSeedRules

/-! A checked range of the quotient's seed layers and rate rows. -/

namespace PEPSProofs.ReadoutBorn.OrderSixteenRate.CountShard1

open LongRateCertificate

noncomputable section

private def rows (i : ℕ) : Bool := seedRowCheck (199111 + i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
certify_rate_check rows on 199111 in chunks of 512 as rowsChecked

theorem checked : checkedSpan seedRowCheck 199111 199111 = true :=
  checkedSpan_shift seedRowCheck 199111 199111 rowsChecked

end

end PEPSProofs.ReadoutBorn.OrderSixteenRate.CountShard1
