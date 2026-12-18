import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenMass
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenSeed

/-! Certify the manuscript polygon series from the finite prefix alone,
using the checked sixteen-return rate and eighteen-turn closure cap. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

/-- The remaining finite prefix suffices for the original radius and
polygon-mass threshold. -/
theorem polygonSeries_le_of_orderSixteen_prefix
    (hPrefix : (∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^
      (2 * k + 4)) ≤ 3053 / 100000) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 :=
  OrderSixteenRate.baseData.polygonSeries_le_of_orderSixteen_seed OrderSixteenRate.orderSixteen_checkedSeed
    OrderSixteenRate.seedWeight_start_le hPrefix

end PEPSProofs.ReadoutBorn
