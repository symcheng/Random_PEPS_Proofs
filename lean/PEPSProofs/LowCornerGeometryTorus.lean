import PEPSProofs.LowCornerGeometry
import TNLean.PEPS.TorusTranslation
import TNLean.PEPS.TorusIncidentCoordinates
import TNLean.PEPS.Examples.HoneycombCluster
import Mathlib.Tactic.Abel

/-! The translation argument applies even for the three-by-three torus. -/

namespace PEPSProofs.LowCorner

open TNLean.PEPS (TorusVertex torusGraph torusIncidentLegEquiv incidentEdgeEquivNeighborFinset translate)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

omit [Fact (2 < L)] in
private theorem shift_adj {x y : TorusVertex L L} (a : TorusVertex L L)
    (h : (torusGraph L L).Adj x y) : (torusGraph L L).Adj (x + a) (y + a) := by
  exact (translate a.1 a.2).map_rel_iff.mpr h

omit [Fact (2 < L)] in
private theorem missing_corner {x y z : TorusVertex L L}
    (hy : (torusGraph L L).Adj x y) (hz : (torusGraph L L).Adj x z)
    (h : Opposite (torusGraph L L) x y z) : y + z - x = x := by
  apply h
  · have hs := shift_adj (y - x) hz
    rwa [show x + (y - x) = y by abel, show z + (y - x) = y + z - x by abel] at hs
  · have hs := shift_adj (z - x) hy
    rwa [show x + (z - x) = z by abel, show y + (z - x) = y + z - x by abel] at hs

theorem torus_grid : Grid (torusGraph L L) := by
  constructor
  · intro x
    let e := (torusIncidentLegEquiv x).trans
      (incidentEdgeEquivNeighborFinset (torusGraph L L) x)
    simpa only [SimpleGraph.degree, Fintype.card_coe, Fintype.card_fin] using
      (Fintype.card_congr e).symm
  · intro x y z w hy hz hw hz' hw'
    exact add_left_cancel (sub_left_inj.mp
      ((missing_corner hy hz hz').trans (missing_corner hy hw hw').symm))

end PEPSProofs.LowCorner
