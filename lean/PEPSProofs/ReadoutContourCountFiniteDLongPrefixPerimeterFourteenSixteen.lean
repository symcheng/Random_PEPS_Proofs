import PEPSProofs.ReadoutContourCountFiniteDLongPrefixPacked

/-! Exact perimeter-fourteen and perimeter-sixteen coefficients. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem elementaryPolygonCount_five : elementaryPolygonCount 5 = 588 := by
  rw [elementaryPolygonCount_eq_bitset]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem elementaryPolygonCount_six : elementaryPolygonCount 6 = 2938 := by
  rw [elementaryPolygonCount_eq_bitset]
  decide +kernel

end PEPSProofs.ReadoutBorn
