import PEPSProofs.ReadoutContourCountFiniteDLongTenReturnEvaluation

/-! Kernel evaluation of the four packed endpoint profiles. -/

namespace PEPSProofs.ReadoutBorn.TenReturnData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem data_checked : data.check = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
certify_ten_return_endpoints 18

def endpointDigitsChecked (code : ℕ) : Bool :=
  (List.range 361).all fun j ↦ decide ((code >>> (30 * j)) % 2 ^ 30 ≤ 738690)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem east_digits : endpointDigitsChecked packedRoot_18_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem north_digits : endpointDigitsChecked packedRoot_18_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem west_digits : endpointDigitsChecked packedRoot_18_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem south_digits : endpointDigitsChecked packedRoot_18_3 = true := by decide +kernel

end PEPSProofs.ReadoutBorn.TenReturnData
