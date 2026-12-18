import PEPSProofs.GaugeGroupingRectangleWireGrid
import TNLean.PEPS.TorusEdgeBlockingCrossing

/-! The boundary relay paths lie in the shell outside the central circuit rectangle. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]


omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
theorem rectangleWireGridSite_val {a b h w : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (v : Fin w × Fin h) :
    let z := rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega)
      (a : ZMod L) (b : ZMod L) v
    z.1.val = a + v.1.val ∧ z.2.val = b + v.2.val := by
  change ((a : ZMod L) + (v.1.val : ZMod L)).val = _ ∧
    ((b : ZMod L) + (v.2.val : ZMod L)).val = _
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast_of_lt (show a + v.1.val < L by have := v.1.isLt; omega),
    ZMod.val_natCast_of_lt (show b + v.2.val < L by have := v.2.isLt; omega)]
  exact ⟨rfl, rfl⟩

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- The checked chart is a bijection onto the native coordinate rectangle. -/
noncomputable def rectangleWireGridSiteEquiv {a b h w : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) :
    Fin w × Fin h ≃ {v : TorusVertex L L // v ∈ torusContiguousRectangle a b w h} := by
  let E := rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega)
    (a : ZMod L) (b : ZMod L)
  refine Equiv.ofBijective (fun v ↦ ⟨E v, ?_⟩) ?_
  · obtain ⟨h₁, h₂⟩ := rectangleWireGridSite_val hx hy v
    rw [mem_torusContiguousRectangle]
    rw [h₁, h₂]
    have h₁' := v.1.isLt
    have h₂' := v.2.isLt
    omega
  · constructor
    · intro x y h
      exact E.injective (congrArg Subtype.val h)
    · intro z
      have hz := mem_torusContiguousRectangle a b w h z.val |>.mp z.property
      let x : Fin w := ⟨z.val.1.val - a, by omega⟩
      let y : Fin h := ⟨z.val.2.val - b, by omega⟩
      refine ⟨(x,y), Subtype.ext (torusVertex_eq_of_val_eq ?_ ?_)⟩
      · rw [(rectangleWireGridSite_val hx hy (x,y)).1]
        dsimp [x]
        omega
      · rw [(rectangleWireGridSite_val hx hy (x,y)).2]
        dsimp [y]
        omega

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- The central block after removing the four strips of thickness 2s. -/
def gaugeReferenceCore (a b h w s : ℕ) : Finset (TorusVertex L L) :=
  torusContiguousRectangle (a + 2 * s) (b + 2 * s) (w - 4 * s) (h - 4 * s)

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- The union of the four boundary strips. -/
def gaugeReferenceShell (a b h w s : ℕ) : Finset (TorusVertex L L) :=
  SDiff.sdiff (torusContiguousRectangle a b w h) (gaugeReferenceCore a b h w s)

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem gaugeReferenceCore_subset {a b h w s : ℕ} (hh : 4 * s ≤ h) (hw : 4 * s ≤ w) :
    (gaugeReferenceCore a b h w s : Finset (TorusVertex L L)) ⊆ torusContiguousRectangle a b w h := by
  intro v hv
  simp only [gaugeReferenceCore, mem_torusContiguousRectangle] at hv ⊢
  omega

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem gaugeReferenceShell_disjoint_core (a b h w s : ℕ) :
    Disjoint (gaugeReferenceShell a b h w s : Finset (TorusVertex L L)) (gaugeReferenceCore a b h w s) :=
  Finset.disjoint_left.mpr fun _ hy hz ↦ (Finset.mem_sdiff.mp hy).2 hz

omit [Fact (1 < L)] [Fact (2 < L)] in
theorem gaugeReferenceShell_union_core {a b h w s : ℕ} (hh : 4 * s ≤ h) (hw : 4 * s ≤ w) :
    (gaugeReferenceShell a b h w s : Finset (TorusVertex L L)) ∪ gaugeReferenceCore a b h w s =
      torusContiguousRectangle a b w h :=
  Finset.sdiff_union_of_subset (gaugeReferenceCore_subset hh hw)

theorem boundaryWirePosition_eq_none_iff {n s : ℕ} (z : Fin n) :
    boundaryWirePosition s z = none ↔ 2 * s ≤ z.val ∧ 2 * s ≤ n - 1 - z.val := by
  unfold boundaryWirePosition
  split
  · next h =>
    simp only [reduceCtorEq, false_iff, not_and_or, not_le]
    exact Or.inl h
  · next h =>
    split
    · next hh =>
      simp only [reduceCtorEq, false_iff, not_and_or, not_le]
      exact Or.inr hh
    · exact iff_of_true rfl ⟨Nat.le_of_not_gt h, Nat.le_of_not_gt ‹¬ _›⟩

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- A site is in the native shell exactly when at least one axis carries a boundary path. -/
theorem rectangleWireGridSite_mem_shell {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hh : 4 * s ≤ h) (hw : 4 * s ≤ w) (z : Fin w × Fin h) :
    (rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega)
      (a : ZMod L) (b : ZMod L) z) ∈ gaugeReferenceShell a b h w s ↔
        boundaryWirePosition s z.1 ≠ none ∨ boundaryWirePosition s z.2 ≠ none := by
  let E := rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega)
    (a : ZMod L) (b : ZMod L)
  obtain ⟨hx', hy'⟩ := rectangleWireGridSite_val hx hy z
  change E z ∈ gaugeReferenceShell a b h w s ↔ _
  simp only [gaugeReferenceShell, Finset.mem_sdiff, gaugeReferenceCore, mem_torusContiguousRectangle,
    ne_eq, boundaryWirePosition_eq_none_iff]
  rw [hx', hy']
  have := z.1.isLt
  have := z.2.isLt
  omega

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- Every site strictly before a boundary path's terminal edge belongs to the shell. -/
theorem rectangleBoundaryWireSite_mem_shell {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hh : 4 * s < h) (hw : 4 * s < w)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s)) :
    (rectangleWireGridSite (show h ≤ L by omega) (show w ≤ L by omega) (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireSite (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega) e t))
      ∈ gaugeReferenceShell a b h w s := by
  rw [rectangleWireGridSite_mem_shell hx hy hh.le hw.le]
  rcases e with ⟨a, y⟩ | ⟨a, x⟩
  · left
    change boundaryWirePosition s (boundaryWireAxisSite (by omega : 2 * s ≤ w) a t) ≠ none
    rw [boundaryWirePosition_axisSite hw a t]
    intro h
    cases h
  · right
    change boundaryWirePosition s (boundaryWireAxisSite (by omega : 2 * s ≤ h) a t) ≠ none
    rw [boundaryWirePosition_axisSite hh a t]
    intro h
    cases h


private def terminalBoundaryLeg {h w s : ℕ} (hh : 4 * s ≤ h) (hw : 4 * s ≤ w) :
    RectangleBoundaryLeg (h - 4 * s) (w - 4 * s) → RectangleBoundaryLeg h w
  | .inl (f, y) => .inl (f, ⟨2 * s + y.val, by have := y.isLt; omega⟩)
  | .inr (f, x) => .inr (f, ⟨2 * s + x.val, by have := x.isLt; omega⟩)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
/-- Each bound on the central block is inherited from the outer rectangle. -/
private theorem gaugeCore_fits {a b h w s : ℕ} (hh : 4 * s < h) (hw : 4 * s < w)
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L) :
    0 < h - 4 * s ∧ 0 < w - 4 * s ∧ (a + 2 * s) + (w - 4 * s) ≤ L ∧
      (b + 2 * s) + (h - 4 * s) ≤ L ∧ h - 4 * s < L ∧ w - 4 * s < L := by
  omega

/-- The native bonds exposed by the core are the terminal bonds of its perpendicular boundary paths. -/
theorem rectangleBoundaryWireEdge_coreTerminal {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hh : 4 * s < h) (hw : 4 * s < w)
    (hfit : h < L) (wfit : w < L) (e : RectangleBoundaryLeg (h - 4 * s) (w - 4 * s)) :
    let hf := gaugeCore_fits hh hw hx hy hfit wfit
    rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireEdge (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega)
        (terminalBoundaryLeg hh.le hw.le e, Fin.last (2 * s))) =
      (nativeRectangleBoundaryLegEquiv (a + 2 * s) (b + 2 * s) (h - 4 * s) (w - 4 * s)
        hf.2.1 hf.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2 hf.2.2.2.2.1 e).val := by
  dsimp only
  rw [← rectangleBoundaryWireEdge_outer (s := 0) (Nat.zero_le _) (Nat.zero_le _)]
  rcases e with ⟨far, y⟩ | ⟨far, x⟩
  · cases far
    · change torusRightEdge ((a : ZMod L) + ((2 * s : ℕ) : ZMod L) - 1,
        (b : ZMod L) + ((2 * s + y.val : ℕ) : ZMod L)) =
        torusRightEdge (((a + 2 * s : ℕ) : ZMod L) + (((0 : Fin (2 * 0 + 1)).val : ℕ) : ZMod L) - 1,
          ((b + 2 * s : ℕ) : ZMod L) + (y.val : ZMod L))
      simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_add, add_zero, add_assoc]
    · change torusRightEdge ((a : ZMod L) + ((w - 2 * s : ℕ) : ZMod L) - 1,
        (b : ZMod L) + ((2 * s + y.val : ℕ) : ZMod L)) =
        torusRightEdge (((a + 2 * s : ℕ) : ZMod L) + ((w - 4 * s - 0 : ℕ) : ZMod L) - 1,
          ((b + 2 * s : ℕ) : ZMod L) + (y.val : ZMod L))
      have he : ((2 * s : ℕ) : ZMod L) + ((w - 4 * s : ℕ) : ZMod L) =
          ((w - 2 * s : ℕ) : ZMod L) := by
        rw [← Nat.cast_add, show 2 * s + (w - 4 * s) = w - 2 * s by omega]
      simp only [Nat.sub_zero, Nat.cast_add, add_assoc, he]
  · cases far
    · change torusUpEdge ((a : ZMod L) + ((2 * s + x.val : ℕ) : ZMod L),
        (b : ZMod L) + ((2 * s : ℕ) : ZMod L) - 1) =
        torusUpEdge (((a + 2 * s : ℕ) : ZMod L) + (x.val : ZMod L),
          ((b + 2 * s : ℕ) : ZMod L) + (((0 : Fin (2 * 0 + 1)).val : ℕ) : ZMod L) - 1)
      simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_add, add_zero, add_assoc]
    · change torusUpEdge ((a : ZMod L) + ((2 * s + x.val : ℕ) : ZMod L),
        (b : ZMod L) + ((h - 2 * s : ℕ) : ZMod L) - 1) =
        torusUpEdge (((a + 2 * s : ℕ) : ZMod L) + (x.val : ZMod L),
          ((b + 2 * s : ℕ) : ZMod L) + ((h - 4 * s - 0 : ℕ) : ZMod L) - 1)
      have he : ((2 * s : ℕ) : ZMod L) + ((h - 4 * s : ℕ) : ZMod L) =
          ((h - 2 * s : ℕ) : ZMod L) := by
        rw [← Nat.cast_add, show 2 * s + (h - 4 * s) = h - 2 * s by omega]
      simp only [Nat.sub_zero, Nat.cast_add, add_assoc, he]

/-- Consequently every shell-to-core bond carries the terminal label of a boundary path. -/
theorem gaugeReferenceCore_boundary_is_terminal {a b h w s : ℕ}
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hh : 4 * s < h) (hw : 4 * s < w)
    (hfit : h < L) (wfit : w < L) (e : Edge (torusGraph L L))
    (he : IsRegionBoundaryEdge (gaugeReferenceCore a b h w s) e) :
    ∃ f : RectangleBoundaryLeg h w,
      rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)
        (rectangleBoundaryWireEdge (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega)
          (f, Fin.last (2 * s))) = e := by
  let hf := gaugeCore_fits hh hw hx hy hfit wfit
  let E := nativeRectangleBoundaryLegEquiv (a + 2 * s) (b + 2 * s) (h - 4 * s) (w - 4 * s)
    hf.2.1 hf.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2 hf.2.2.2.2.1
  obtain ⟨f, hE⟩ := E.surjective ⟨e, he⟩
  refine ⟨terminalBoundaryLeg hh.le hw.le f, ?_⟩
  rw [rectangleBoundaryWireEdge_coreTerminal hx hy hh hw hfit wfit f]
  exact congrArg Subtype.val hE

end PEPSProofs.GaugeGrouping
