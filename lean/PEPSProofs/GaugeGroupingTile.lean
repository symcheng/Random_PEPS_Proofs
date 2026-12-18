import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! Exact square-grid routes for an adjacent two-wire gate in a three-wire circuit. -/

namespace PEPSProofs.GaugeGrouping

abbrev GateTileSite := Fin 6 × Fin 7

/-- A horizontal or vertical nearest-neighbor step in the gate tile. -/
def tileAdjacent (a b : GateTileSite) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

instance : DecidableRel tileAdjacent := fun a b ↦
  inferInstanceAs (Decidable ((a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))))

inductive GateTileRoute
  | upperInput | lowerInput | upperOutput | lowerOutput | idle
  deriving DecidableEq

/-- The two interacting tracks enter the west and south legs of the gate site and leave
its north and east legs. The idle track passes through on the remaining row. -/
def gateTileRoute : Bool → GateTileRoute → List GateTileSite
  | false, .upperInput => [(0,3), (1,3), (1,2), (1,1), (2,1)]
  | false, .lowerInput => [(0,0), (1,0), (2,0), (2,1)]
  | false, .upperOutput => [(2,1), (2,2), (2,3), (3,3), (4,3), (5,3)]
  | false, .lowerOutput => [(2,1), (3,1), (3,0), (4,0), (5,0)]
  | false, .idle => [(0,6), (1,6), (2,6), (3,6), (4,6), (5,6)]
  | true, .upperInput => [(0,6), (1,6), (1,5), (1,4), (2,4)]
  | true, .lowerInput => [(0,3), (1,3), (2,3), (2,4)]
  | true, .upperOutput => [(2,4), (2,5), (2,6), (3,6), (4,6), (5,6)]
  | true, .lowerOutput => [(2,4), (3,4), (3,3), (4,3), (5,3)]
  | true, .idle => [(0,0), (1,0), (2,0), (3,0), (4,0), (5,0)]

/-- The actual gate vertex, shifted by three rows when the upper two tracks interact. -/
def gateTileCenter (upper : Bool) : GateTileSite :=
  if upper then (2,4) else (2,1)

theorem gateTileRoute_isChain (upper : Bool) (r : GateTileRoute) :
    (gateTileRoute upper r).IsChain tileAdjacent := by
  cases upper <;> cases r <;> decide

theorem gateTileRoute_nodup (upper : Bool) (r : GateTileRoute) :
    (gateTileRoute upper r).Nodup := by
  cases upper <;> cases r <;> decide

theorem gateTileRoutes_disjoint_awayFrom_gate (upper : Bool) (r s : GateTileRoute)
    (hrs : r ≠ s) (x : GateTileSite) (hr : x ∈ gateTileRoute upper r) (hs : x ∈ gateTileRoute upper s) :
    x = gateTileCenter upper := by
  cases upper <;> cases r <;> cases s <;> (try contradiction) <;>
    simp [gateTileRoute, gateTileCenter] at hr hs ⊢ <;> aesop

theorem gateTile_idle_avoids_gate (upper : Bool) :
    gateTileCenter upper ∉ gateTileRoute upper .idle := by
  cases upper <;> decide

/-- The order of the boundary labels is identical on the two sides of the tile. -/
theorem gateTileRoute_boundaries (upper : Bool) :
    (gateTileRoute upper .upperInput).head? = (gateTileRoute upper .upperOutput).getLast?.map
      (fun (_, y) ↦ ((0 : Fin 6), y)) ∧
    (gateTileRoute upper .lowerInput).head? = (gateTileRoute upper .lowerOutput).getLast?.map
      (fun (_, y) ↦ ((0 : Fin 6), y)) ∧
    (gateTileRoute upper .idle).head? = (gateTileRoute upper .idle).getLast?.map
      (fun (_, y) ↦ ((0 : Fin 6), y)) := by
  cases upper <;> decide

/-- As incident at the central tensor, the four routes use the west, south, north, and east ports. -/
theorem gateTileRoute_ports (upper : Bool) :
    let g := gateTileCenter upper
    (gateTileRoute upper .upperInput).getLast? = some g ∧
    (gateTileRoute upper .lowerInput).getLast? = some g ∧
    (gateTileRoute upper .upperOutput).head? = some g ∧
    (gateTileRoute upper .lowerOutput).head? = some g ∧
    (gateTileRoute upper .upperInput).reverse[1]? = some (1, g.2) ∧
    (gateTileRoute upper .lowerInput).reverse[1]? = some (2, g.2 - 1) ∧
    (gateTileRoute upper .upperOutput)[1]? = some (2, g.2 + 1) ∧
    (gateTileRoute upper .lowerOutput)[1]? = some (3, g.2) := by
  cases upper <;> decide

end PEPSProofs.GaugeGrouping
