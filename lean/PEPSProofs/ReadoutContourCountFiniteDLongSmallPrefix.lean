import PEPSProofs.ReadoutContourCountFiniteDLongPrefix

/-! Small exact coefficients from the canonical pruned traversal. -/

namespace PEPSProofs.ReadoutBorn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem elementaryPolygonCount_three : elementaryPolygonCount 3 = 28 := by
  rw [elementaryPolygonCount_eq_pruned]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem elementaryPolygonCount_four : elementaryPolygonCount 4 = 124 := by
  rw [elementaryPolygonCount_eq_pruned]
  decide +kernel

end PEPSProofs.ReadoutBorn
