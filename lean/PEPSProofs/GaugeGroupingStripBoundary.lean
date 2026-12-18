import PEPSProofs.GaugeGroupingTileComposition

/-! Track boundaries and inherited labels of a native rectangular gate strip. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

private abbrev Region := Finset (TorusVertex L L)
private abbrev Boundary (R : Region (L := L)) :=
  {e : Edge (torusGraph L L) // IsRegionBoundaryEdge R e}

/-- The ambient bond of a horizontal track at a rectangular strip's west or east end. -/
def gaugeStripSideEdge (a b n : ℕ) (east : Bool) (i : Fin 3) :
    Edge (torusGraph L L) :=
  gaugeRectangleSeamEdge 0 b (if east then a + n else a) (gateTrackRow i)

theorem gaugeStripSideEdge_endpoints {a b n : ℕ}
    (ha : 0 < a) (hx : a + n < L) (hy : b + 7 ≤ L) (east : Bool) (i : Fin 3) :
    let x := if east then a + n else a
    (gaugeStripSideEdge a b n east i : Edge (torusGraph L L)).1.1.1.val = x - 1 ∧
      (gaugeStripSideEdge a b n east i : Edge (torusGraph L L)).1.1.2.val = b + (gateTrackRow i).val ∧
      (gaugeStripSideEdge a b n east i : Edge (torusGraph L L)).1.2.1.val = x ∧
      (gaugeStripSideEdge a b n east i : Edge (torusGraph L L)).1.2.2.val = b + (gateTrackRow i).val := by
  let x := if east then a + n else a
  have hpos : 0 < x := by cases east <;> simp [x] <;> omega
  have hlt : 0 + x < L := by cases east <;> simp [x] <;> omega
  dsimp only
  simpa only [gaugeStripSideEdge, x, Nat.zero_add] using gaugeRectangleSeamEdge_endpoints (a := 0) hpos hlt hy (gateTrackRow i)

theorem gaugeStripSideEdge_boundary {a b n : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hx : a + n < L) (hy : b + 7 ≤ L) (east : Bool) (i : Fin 3) :
    IsRegionBoundaryEdge (torusContiguousRectangle a b n 7)
      (gaugeStripSideEdge a b n east i : Edge (torusGraph L L)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := gaugeStripSideEdge_endpoints ha hx hy east i
  have hi := (gateTrackRow i).isLt
  simp only [IsRegionBoundaryEdge, mem_torusContiguousRectangle, h₁, h₂, h₃, h₄]
  cases east <;> simp <;> omega

/-- A strip's boundary subtype at a specified west or east track. -/
noncomputable def gaugeStripTrack {a b n : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hx : a + n < L) (hy : b + 7 ≤ L)
    (east : Bool) (i : Fin 3) :
    Boundary (L := L) (torusContiguousRectangle a b n 7) :=
  ⟨gaugeStripSideEdge a b n east i, gaugeStripSideEdge_boundary ha hn hx hy east i⟩

/-- The west track of the joined strip belongs only to the left rectangle. -/
theorem gaugeStrip_west_not_incident_right {a b n m : ℕ}
    (ha : 0 < a) (hn : 0 < n) (hx : a + n + m < L) (hy : b + 7 ≤ L) (i : Fin 3) :
    ¬ IsRegionIncidentEdge (torusContiguousRectangle (a + n) b m 7)
      (gaugeStripSideEdge a b (n + m) false i : Edge (torusGraph L L)) := by
  have hlt : a + (n + m) < L := by omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := gaugeStripSideEdge_endpoints ha hlt hy false i
  simp only [IsRegionIncidentEdge, mem_torusContiguousRectangle, Bool.false_eq_true,
    ite_false, h₁, h₂, h₃, h₄]
  omega

/-- The east track of the joined strip belongs only to the right rectangle. -/
theorem gaugeStrip_east_not_incident_left {a b n m : ℕ}
    (ha : 0 < a) (hm : 0 < m) (hx : a + n + m < L) (hy : b + 7 ≤ L) (i : Fin 3) :
    ¬ IsRegionIncidentEdge (torusContiguousRectangle a b n 7)
      (gaugeStripSideEdge a b (n + m) true i : Edge (torusGraph L L)) := by
  have hlt : a + (n + m) < L := by omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := gaugeStripSideEdge_endpoints ha hlt hy true i
  simp only [IsRegionIncidentEdge, mem_torusContiguousRectangle, ite_true, h₁, h₂, h₃, h₄]
  omega

variable [Fact (2 < L)]

/-- The tile's local track ports agree with the boundary of its coordinate rectangle. -/
theorem nativeGateTileTrack_val_eq_strip (hL : 8 ≤ L) {a b : ℕ}
    (ha : 0 < a) (east : Bool) (i : Fin 3) :
    (nativeGateTileTrack hL (a : ZMod L) (b : ZMod L) east i).val =
      gaugeStripSideEdge a b 6 east i := by
  cases east
  · simpa only [Nat.zero_add, nativeGateTileTrack, gateTileTrackEdge, gaugeStripSideEdge,
      Bool.false_eq_true, ite_false] using
      gateTileTorusEdge_west_seam hL (a := 0) (b := b) ha (gateTrackRow i)
  · have hh : gaugeRectangleSeamEdge a b 6 (gateTrackRow i) =
        (gaugeRectangleSeamEdge 0 b (a + 6) (gateTrackRow i) : Edge (torusGraph L L)) := by
        simp only [gaugeRectangleSeamEdge, Nat.zero_add]
    exact (gateTileTorusEdge_east_seam hL a b (gateTrackRow i)).trans hh

end PEPSProofs.GaugeGrouping
