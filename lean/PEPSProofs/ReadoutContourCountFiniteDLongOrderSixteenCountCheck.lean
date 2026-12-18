import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenCountShard0
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenCountShard1
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenCountShard2
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenCountShard3

/-! Assemble the quotient's kernel-checked finite rate table. -/

namespace PEPSProofs.ReadoutBorn.OrderSixteenRate

open LongRateCertificate

theorem quotientRowsChecked : checkedSpan seedRowCheck 0 (countStates * 23) = true :=
  checkedSpan_join _ 0 398222 398222
    (checkedSpan_join _ 0 199111 199111 CountShard0.checked CountShard1.checked)
    (checkedSpan_join _ 398222 199111 199111 CountShard2.checked CountShard3.checked)

end PEPSProofs.ReadoutBorn.OrderSixteenRate
