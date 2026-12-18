import PEPSProofs.ReadoutContourCountDualCycle
import PEPSProofs.ReadoutContourCountCycleCode
import PEPSProofs.ReadoutContourCountBoxOrigin

/-! Injective polygon codes for actual padded regions with connected
interior and exterior. This is the filled-shape and individual-hole
case of the contour encoding. -/

open scoped BigOperators
open ManyBody (SquareLatticeVertex squareLatticeGraph)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

structure BoxPolygonCode (w h : ℕ) where
  origin : DualCorner w h
  halfPerimeterExcess : ℕ
  word : Fin (2 * halfPerimeterExcess + 2) → Fin 3
  valid : isPolygon word

/-- The whole corner walk read from a polygon word and its placement. -/
def BoxPolygonCode.absoluteVertices (c : BoxPolygonCode w h) : List (ℤ × ℤ) :=
  gridPoint c.origin :: (polygonVertices c.word).map fun p ↦ p + gridPoint c.origin

abbrev SimpleBoxRegion (w h : ℕ) :=
  {S : Finset (SquareLatticeVertex w h) // HasCellPadding S ∧
    ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected ∧
    ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).Connected}

def boxPerimeter (S : Finset (SquareLatticeVertex w h)) : ℕ :=
  (contourDualGraph w h (boxCellContour S)).edgeFinset.card

private theorem exists_boxPolygonCode (S : SimpleBoxRegion w h) :
    ∃ code : BoxPolygonCode w h,
      ∃ p : (contourDualGraph w h (boxCellContour S.val)).Walk code.origin code.origin,
        p.IsCycle ∧ trailEdgeGraph p = contourDualGraph w h (boxCellContour S.val) ∧
        p.length = 2 * code.halfPerimeterExcess + 4 ∧ code.absoluteVertices = p.support.map gridPoint ∧
        ∃ v ∈ S.val, (∀ u ∈ S.val, toLex v ≤ toLex u) ∧ code.origin = cellLowerCorner v := by
  obtain ⟨a, p, hc, hEq⟩ := exists_simple_cycle_eq_boxCellBoundary S.val S.property.1
    S.property.2.1 S.property.2.2
  obtain ⟨b, q, hqc, hqEq, hMin, hEast, hNorth⟩ :=
    exists_grid_cycle_east_at_first_corner (contourDualGraph_le (boxCellContour S.val)) hc
  obtain ⟨n, words, hLen, hPoly, hVerts⟩ :=
    canonical_grid_cycle_polygon_word (contourDualGraph_le (boxCellContour S.val)) hqc hMin hEast hNorth
  refine ⟨⟨b, n, words, hPoly⟩, q, hqc, hqEq.trans hEq, hLen, ?_,
    boxContour_origin_eq_first_cell S.val q hqc (hqEq.trans hEq) hMin hEast⟩
  change gridPoint b :: (polygonVertices words).map (fun p ↦ p + gridPoint b) = q.support.map gridPoint
  rw [hVerts, List.map_map]
  rw [show (fun p ↦ p + gridPoint b) ∘ (fun v ↦ gridPoint v - gridPoint b) = gridPoint from
    funext fun v ↦ sub_add_cancel _ _]
  cases q <;> rfl

private theorem boxCellContour_injective :
    Function.Injective (fun S : Finset (SquareLatticeVertex w h) ↦ contourDualGraph w h (boxCellContour S)) := by
  intro S T hG
  change contourDualGraph w h (boxCellContour S) = contourDualGraph w h (boxCellContour T) at hG
  have mask_eq : ∀ (v u : ZMod 2), (v ≠ 0 ↔ u ≠ 0) → v = u := by decide +kernel
  have hVert (x y : ℕ) : (boxCellContour S).vertical x y = (boxCellContour T).vertical x y := by
    rw [← dualVertical_boxCellContour S, ← dualVertical_boxCellContour T]
    by_cases hx : x ≤ w
    · by_cases hy : y < h
      · apply mask_eq
        rw [dualVertical_ne_zero_iff _ hx hy, dualVertical_ne_zero_iff _ hx hy, hG]
      · simp [dualVertical, hy]
    · simp [dualVertical, hx]
  have hColor (x y : ℕ) : (boxCellContour S).color x y = (boxCellContour T).color x y := by
    simp only [EvenGridContour.color, hVert]
  ext v
  have hB := hColor v.1.val v.2.val
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;>
    simp [hS, hT] <;> norm_num [boxCellContour, contourOfCellColors_color, boxCellBit,
      v.1.isLt, v.2.isLt, hS, hT] at hB

private theorem code_perimeter (S : SimpleBoxRegion w h) (code : BoxPolygonCode w h)
    (p : (contourDualGraph w h (boxCellContour S.val)).Walk code.origin code.origin) (hp : p.IsCycle)
    (hG : trailEdgeGraph p = contourDualGraph w h (boxCellContour S.val))
    (hLen : p.length = 2 * code.halfPerimeterExcess + 4) :
    boxPerimeter S.val = 2 * code.halfPerimeterExcess + 4 := by
  have hEdges : (contourDualGraph w h (boxCellContour S.val)).edgeFinset = p.edges.toFinset := by
    ext e
    obtain ⟨a, b⟩ := e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset]
    have he : (contourDualGraph w h (boxCellContour S.val)).Adj a b ↔ (trailEdgeGraph p).Adj a b := by rw [hG]
    exact he.trans (trailEdgeGraph_adj_iff p)
  rw [boxPerimeter, hEdges, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges, hLen]

/-- The pointed code stores the exact perimeter and starts at the
lower-left corner of the first selected cell in scan order. -/
theorem exists_injective_boxPolygonCode_first_cell :
    ∃ encode : SimpleBoxRegion w h → BoxPolygonCode w h, Function.Injective encode ∧
      (∀ S, boxPerimeter S.val = 2 * (encode S).halfPerimeterExcess + 4) ∧
      ∀ S, ∃ v ∈ S.val, (∀ u ∈ S.val, toLex v ≤ toLex u) ∧ (encode S).origin = cellLowerCorner v := by
  classical
  choose code p hCycle hGraph hLen hVerts hOrigin using (exists_boxPolygonCode (w := w) (h := h))
  refine ⟨code, ?_, fun S ↦ code_perimeter S (code S) (p S) (hCycle S) (hGraph S) (hLen S), hOrigin⟩
  intro S T hCode
  apply Subtype.ext
  apply boxCellContour_injective
  have hMapped : (p S).support.map gridPoint = (p T).support.map gridPoint :=
    (hVerts S).symm.trans ((congrArg BoxPolygonCode.absoluteVertices hCode).trans (hVerts T))
  have hs : (p S).support = (p T).support :=
    List.map_injective_iff.mpr gridPoint_injective hMapped
  have hSameEdges : (p S).edges = (p T).edges := by
    rw [Walk.edges_eq_zipWith_support, Walk.edges_eq_zipWith_support, hs]
  calc
    _ = trailEdgeGraph (p S) := (hGraph S).symm
    _ = trailEdgeGraph (p T) := by
      ext x y
      rw [trailEdgeGraph_adj_iff, trailEdgeGraph_adj_iff, hSameEdges]
    _ = _ := hGraph T

/-- In a fixed box, the actual boundary of each filled connected
shape or individual hole admits an injective pointed polygon encoding
with the correct perimeter. -/
theorem exists_injective_boxPolygonCode :
    ∃ encode : SimpleBoxRegion w h → BoxPolygonCode w h, Function.Injective encode ∧
      ∀ S, boxPerimeter S.val = 2 * (encode S).halfPerimeterExcess + 4 := by
  obtain ⟨encode, hi, hp, _⟩ := exists_injective_boxPolygonCode_first_cell (w := w) (h := h)
  exact ⟨encode, hi, hp⟩

end PEPSProofs.ReadoutBorn
