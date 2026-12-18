import PEPSProofs.GaugeGroupingTileTorus
import TNLean.PEPS.TorusEdgeBlockingCrossing
import TNLean.PEPS.GraphOpenRegionGluing

/-! Joining bonds for the horizontal strips in the arbitrary-gauge rectangle. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- A nonwrapping gate tile occupies the corresponding TNLean coordinate rectangle. -/
theorem gateTileTorusRegion_eq_rectangle (hL : 8 ≤ L) {a b : ℕ}
    (ha : a + 6 ≤ L) (hb : b + 7 ≤ L) :
    gateTileTorusRegion hL (a : ZMod L) (b : ZMod L) =
      torusContiguousRectangle a b 6 7 := by
  ext v
  rw [mem_torusContiguousRectangle]
  constructor
  · intro hv
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_map.mp hv
    change a ≤ ((a : ZMod L) + (x.val : ZMod L)).val ∧
      ((a : ZMod L) + (x.val : ZMod L)).val < a + 6 ∧
      b ≤ ((b : ZMod L) + (y.val : ZMod L)).val ∧
      ((b : ZMod L) + (y.val : ZMod L)).val < b + 7
    have hx := x.isLt
    have hy := y.isLt
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast_of_lt (show a + x.val < L by omega),
      ZMod.val_natCast_of_lt (show b + y.val < L by omega)]
    omega
  · rintro ⟨hx₁, hx₂, hy₁, hy₂⟩
    let x : Fin 6 := ⟨v.1.val - a, by omega⟩
    let y : Fin 7 := ⟨v.2.val - b, by omega⟩
    refine Finset.mem_map.mpr ⟨(x, y), Finset.mem_univ _, ?_⟩
    apply torusVertex_eq_of_val_eq
    · change ((a : ZMod L) + (x.val : ZMod L)).val = v.1.val
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by dsimp [x]; omega)]
      dsimp [x]
      omega
    · change ((b : ZMod L) + (y.val : ZMod L)).val = v.2.val
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by dsimp [y]; omega)]
      dsimp [y]
      omega

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem gaugeRectangle_disjoint {a b n m h : ℕ} :
    Disjoint (torusContiguousRectangle a b n h : Finset (TorusVertex L L))
      (torusContiguousRectangle (a + n) b m h) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  rw [mem_torusContiguousRectangle] at hv hw
  omega

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem gaugeRectangle_union (a b n m h : ℕ) :
    (torusContiguousRectangle a b n h : Finset (TorusVertex L L)) ∪
      torusContiguousRectangle (a + n) b m h = torusContiguousRectangle a b (n + m) h := by
  ext v
  simp only [Finset.mem_union, mem_torusContiguousRectangle]
  omega

/-- The actual joining bond in a given row of two horizontally adjacent rectangles. -/
def gaugeRectangleSeamEdge (a b n : ℕ) {h : ℕ} (j : Fin h) :
    Edge (torusGraph L L) :=
  torusRightEdge ((a + n - 1 : ℕ), (b + j.val : ℕ))

omit [Fact (2 < L)] in
theorem gaugeRectangleSeamEdge_endpoints {a b n h : ℕ}
    (hn : 0 < n) (hx : a + n < L) (hy : b + h ≤ L) (j : Fin h) :
    (gaugeRectangleSeamEdge a b n j : Edge (torusGraph L L)).1.1.1.val = a + n - 1 ∧
      (gaugeRectangleSeamEdge a b n j : Edge (torusGraph L L)).1.1.2.val = b + j.val ∧
      (gaugeRectangleSeamEdge a b n j : Edge (torusGraph L L)).1.2.1.val = a + n ∧
      (gaugeRectangleSeamEdge a b n j : Edge (torusGraph L L)).1.2.2.val = b + j.val := by
  have hj := j.isLt
  let v : TorusVertex L L := ((a + n - 1 : ℕ), (b + j.val : ℕ))
  have h₁ : v.1.val = a + n - 1 := ZMod.val_natCast_of_lt (by omega)
  have h₂ : v.2.val = b + j.val := ZMod.val_natCast_of_lt (by omega)
  obtain ⟨ht, hh⟩ := torusRightEdge_endpoints_of_lt (p := v) (by rw [h₁]; omega)
  unfold gaugeRectangleSeamEdge
  change (torusRightEdge v).1.1.1.val = _ ∧ (torusRightEdge v).1.1.2.val = _ ∧
    (torusRightEdge v).1.2.1.val = _ ∧ (torusRightEdge v).1.2.2.val = _
  rw [ht, hh]
  change v.1.val = _ ∧ v.2.val = _ ∧ (v.1 + 1).val = _ ∧ v.2.val = _
  rw [ZMod.val_add_of_lt (by rw [h₁, ZMod.val_one]; omega), h₁, h₂, ZMod.val_one]
  omega

omit [Fact (2 < L)] in
/-- The only joining bonds of two adjacent, nonwrapping rectangles are the bonds along their seam. -/
theorem gaugeRectangle_eq_seam {a b n m h : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + h ≤ L)
    (e : RegionJoiningEdge (Γ := torusGraph L L)
      (torusContiguousRectangle a b n h) (torusContiguousRectangle (a + n) b m h)) :
    ∃ j : Fin h, e.val = gaugeRectangleSeamEdge a b n j := by
  have hb := regionJoiningEdge_boundary _ _ gaugeRectangle_disjoint e
  obtain ⟨hl, hr⟩ := hb
  simp only [IsRegionBoundaryEdge, mem_torusContiguousRectangle] at hl hr
  have ho := torusEdge_val_lt e.val
  have he : e.val.1.1.1.val = a + n - 1 ∧ e.val.1.2.1.val = a + n ∧
      e.val.1.1.2.val = e.val.1.2.2.val ∧ b ≤ e.val.1.1.2.val ∧
      e.val.1.1.2.val < b + h := by
    rcases torusEdge_val_cases e.val with ⟨hpar, hstep⟩ | ⟨hpar, hstep⟩
    all_goals
      rcases hl with ⟨hl, hnl⟩ | ⟨hnl, hl⟩ <;>
        rcases hr with ⟨hr, hnr⟩ | ⟨hnr, hr⟩ <;>
        simp only [not_and_or, not_lt, not_le] at hnl hnr <;> omega
  obtain ⟨htx, hhx, hy', hby, hyt⟩ := he
  let j : Fin h := ⟨e.val.1.1.2.val - b, by omega⟩
  refine ⟨j, Subtype.ext (Prod.ext (torusVertex_eq_of_val_eq ?_ ?_)
    (torusVertex_eq_of_val_eq ?_ ?_))⟩
  · rw [htx, (gaugeRectangleSeamEdge_endpoints hn (by omega) hy j).1]
  · rw [(gaugeRectangleSeamEdge_endpoints hn (by omega) hy j).2.1]
    dsimp [j]
    omega
  · rw [hhx, (gaugeRectangleSeamEdge_endpoints hn (by omega) hy j).2.2.1]
  · rw [(gaugeRectangleSeamEdge_endpoints hn (by omega) hy j).2.2.2]
    dsimp [j]
    omega

omit [Fact (2 < L)] in
/-- Each row gives the unique bond from the left rectangle to the right rectangle. -/
noncomputable def gaugeRectangleSeamEquiv {a b n m h : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + h ≤ L) :
    Fin h ≃ RegionJoiningEdge (Γ := torusGraph L L)
      (torusContiguousRectangle a b n h) (torusContiguousRectangle (a + n) b m h) := by
  let seam (j : Fin h) : RegionJoiningEdge (Γ := torusGraph L L)
      (torusContiguousRectangle a b n h) (torusContiguousRectangle (a + n) b m h) :=
    ⟨gaugeRectangleSeamEdge a b n j, by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := gaugeRectangleSeamEdge_endpoints (L := L) (a := a) hn (by omega) hy j
      have hj := j.isLt
      simp only [Finset.mem_union, mem_torusContiguousRectangle, h₁, h₂, h₃, h₄]
      omega⟩
  refine Equiv.ofBijective seam ⟨?_, ?_⟩
  · intro i j hij
    have h := congrArg
      (fun e : RegionJoiningEdge (Γ := torusGraph L L) _ _ ↦ e.val.1.1.2.val) hij
    change (gaugeRectangleSeamEdge a b n i : Edge (torusGraph L L)).1.1.2.val =
      (gaugeRectangleSeamEdge a b n j : Edge (torusGraph L L)).1.1.2.val at h
    rw [(gaugeRectangleSeamEdge_endpoints hn (by omega) hy i).2.1,
      (gaugeRectangleSeamEdge_endpoints hn (by omega) hy j).2.1] at h
    exact Fin.ext (by omega)
  · intro e
    obtain ⟨j, hj⟩ := gaugeRectangle_eq_seam (a := a) hn hm hx hy e
    exact ⟨j, Subtype.ext hj.symm⟩

omit [Fact (2 < L)] in
@[simp] theorem gaugeRectangleSeamEquiv_val {a b n m h : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hx : a + n + m < L) (hy : b + h ≤ L) (j : Fin h) :
    (gaugeRectangleSeamEquiv hn hm hx hy j).val = gaugeRectangleSeamEdge a b n j := rfl

/-- The incoming west port at a seam is the same native bond as the preceding right edge. -/
theorem gateTileTorusEdge_west_seam (hL : 8 ≤ L) {a b n : ℕ} (hn : 0 < n) (j : Fin 7) :
    gateTileTorusEdge hL ((a + n : ℕ) : ZMod L) (b : ZMod L) (.inl (0, j)) =
      gaugeRectangleSeamEdge a b n j := by
  change torusRightEdge (((a + n : ℕ) : ZMod L) + (((0 : Fin 7).val : ℕ) : ZMod L) - 1,
    (b : ZMod L) + (j.val : ZMod L)) =
    torusRightEdge (((a + n - 1 : ℕ) : ZMod L), ((b + j.val : ℕ) : ZMod L))
  rw [show (0 : Fin 7).val = 0 by decide, Nat.cast_zero, add_zero, Nat.cast_add _ j.val]
  have h : ((a + n : ℕ) : ZMod L) = ((a + n - 1 : ℕ) : ZMod L) + 1 := by
    calc
      ((a + n : ℕ) : ZMod L) = ((a + n - 1 + 1 : ℕ) : ZMod L) :=
        congrArg (fun k : ℕ ↦ (k : ZMod L)) (Nat.sub_add_cancel (by omega)).symm
      _ = _ := by rw [Nat.cast_add, Nat.cast_one]
  rw [h, add_sub_cancel_right]

/-- The outgoing east port at a seam is the same native bond as the next west port. -/
theorem gateTileTorusEdge_east_seam (hL : 8 ≤ L) (a b : ℕ) (j : Fin 7) :
    gateTileTorusEdge hL (a : ZMod L) (b : ZMod L) (.inl (6, j)) =
      gaugeRectangleSeamEdge a b 6 j := by
  rw [← gateTileTorusEdge_west_seam hL (a := a) (b := b) (n := 6) (by decide)]
  change torusRightEdge ((a : ZMod L) + (((6 : Fin 7).val : ℕ) : ZMod L) - 1,
    (b : ZMod L) + (j.val : ZMod L)) =
    torusRightEdge (((a + 6 : ℕ) : ZMod L) + (((0 : Fin 7).val : ℕ) : ZMod L) - 1,
      (b : ZMod L) + (j.val : ZMod L))
  rw [show (6 : Fin 7).val = 6 by decide, show (0 : Fin 7).val = 0 by decide,
    Nat.cast_zero, add_zero, Nat.cast_add]

end PEPSProofs.GaugeGrouping
