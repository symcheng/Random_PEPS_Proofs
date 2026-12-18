import PEPSProofs.ReadoutContourCountWeightedHoles
import PEPSProofs.ReadoutContourCountPerimeterBridge
import TNLean.PEPS.Approximation.SquareLatticeConnectivity

/-! Weighted contour bounds for actual padded lattice supports. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open TNLean.PEPS (squareLatticeGraph_connected)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

/-- Sum of perimeter weights over the actual padded connected supports
of size `n`, including supports with holes. -/
theorem weighted_connectedBoxSupport_le_of_summable {n : ℕ} {z : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hz : 0 ≤ z)
    (hs : Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4))) :
    ∑ S : ConnectedBoxSupport w h n, z ^ supportBoundaryCount (squareLatticeGraph w h) S.val ≤
      (Fintype.card (DualCorner w h) : ℝ) * elementaryPolygonSeries z * (1 + elementaryPolygonSeries z) ^ n :=
  weighted_connectedBoxSupport_le_of_perimeter_of_summable hw hh (squareLatticeGraph_connected hw hh) hz hs
    boxPerimeter_eq_supportBoundaryCount

theorem weighted_connectedBoxSupport_le {n : ℕ} {z : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hz : 0 ≤ z) (hz' : z ≤ 5 / 32) :
    ∑ S : ConnectedBoxSupport w h n, z ^ supportBoundaryCount (squareLatticeGraph w h) S.val ≤
      (Fintype.card (DualCorner w h) : ℝ) * elementaryPolygonSeries z * (1 + elementaryPolygonSeries z) ^ n :=
  weighted_connectedBoxSupport_le_of_summable hw hh hz (summable_elementaryPolygonWeights hz hz')

end PEPSProofs.ReadoutBorn
