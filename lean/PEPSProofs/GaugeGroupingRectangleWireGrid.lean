import PEPSProofs.GaugeGroupingBoundaryTensors

/-! Edge coordinates for all boundary wires, in the native TNLean port order. -/

open TNLean.PEPS ManyBody

namespace PEPSProofs.GaugeGrouping

/-- Horizontal and vertical bonds in a rectangle, including its exposed bonds. -/
abbrev RectangleWireGridEdge (h w : ℕ) :=
  (Fin (w + 1) × Fin h) ⊕ (Fin w × Fin (h + 1))

/-- The north, east, south, and west bond grid coordinates of a site. -/
def rectangleWireGridPort {h w : ℕ} (v : Fin w × Fin h) : Fin 4 → RectangleWireGridEdge h w :=
  ![.inr (v.1, v.2.succ), .inl (v.1.succ, v.2), .inr (v.1, v.2.castSucc), .inl (v.1.castSucc, v.2)]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem torusCoordinate_add_nat_injective {n : ℕ} (hn : n ≤ L) (a : ZMod L) :
    Function.Injective (fun x : Fin n ↦ a + (x.val : ZMod L)) := by
  intro i j h
  have he : (i.val : ZMod L) = (j.val : ZMod L) := add_left_cancel h
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hn), ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] at hv
  exact Fin.ext hv

omit [Fact (1 < L)] [Fact (2 < L)] in
/-- Local coordinates of the torus sites of a translated rectangle. -/
def rectangleWireGridSite {h w : ℕ} (hfit : h ≤ L) (wfit : w ≤ L) (a b : ZMod L) :
    Fin w × Fin h ↪ TorusVertex L L where
  toFun v := (a + (v.1.val : ZMod L), b + (v.2.val : ZMod L))
  inj' := fun _ _ h ↦ Prod.ext
    (torusCoordinate_add_nat_injective wfit a (congrArg Prod.fst h))
    (torusCoordinate_add_nat_injective hfit b (congrArg Prod.snd h))

omit [Fact (1 < L)] [Fact (2 < L)] in
private def rectangleWireGridEdgeCode {h w : ℕ} (a b : ZMod L) :
    RectangleWireGridEdge h w → TorusVertex L L ⊕ TorusVertex L L
  | .inl (x, y) => .inl (a + (x.val : ZMod L) - 1, b + (y.val : ZMod L))
  | .inr (x, y) => .inr (a + (x.val : ZMod L), b + (y.val : ZMod L) - 1)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem rectangleWireGridEdgeCode_injective {h w : ℕ} (hfit : h < L) (wfit : w < L)
    (a b : ZMod L) :
    Function.Injective (rectangleWireGridEdgeCode (h := h) (w := w) a b) := by
  rintro (⟨x, y⟩ | ⟨x, y⟩) (⟨x', y'⟩ | ⟨x', y'⟩) he
  · obtain ⟨hx, hy⟩ := Prod.mk.inj (Sum.inl.inj he)
    exact congrArg Sum.inl (Prod.ext
      (torusCoordinate_add_nat_injective wfit a (sub_left_inj.mp hx))
      (torusCoordinate_add_nat_injective hfit.le b hy))
  · cases he
  · cases he
  · obtain ⟨hx, hy⟩ := Prod.mk.inj (Sum.inr.inj he)
    exact congrArg Sum.inr (Prod.ext
      (torusCoordinate_add_nat_injective wfit.le a hx)
      (torusCoordinate_add_nat_injective hfit b (sub_left_inj.mp hy)))

/-- The bounded edge grid embeds into the actual torus bonds, including at a periodic seam. -/
noncomputable def rectangleWireGridEdge {h w : ℕ} (hfit : h < L) (wfit : w < L) (a b : ZMod L) :
    RectangleWireGridEdge h w ↪ Edge (torusGraph L L) :=
  (⟨rectangleWireGridEdgeCode a b, rectangleWireGridEdgeCode_injective hfit wfit a b⟩ :
    RectangleWireGridEdge h w ↪ TorusVertex L L ⊕ TorusVertex L L).trans torusEdgeEquiv.toEmbedding

/-- The geometric wire-grid ports are precisely TNLean's four incident-leg labels. -/
theorem rectangleWireGridEdge_ports {h w : ℕ} (hfit : h < L) (wfit : w < L) (a b : ZMod L)
    (v : Fin w × Fin h) (i : Fin 4) :
    rectangleWireGridEdge hfit wfit a b (rectangleWireGridPort v i) =
      (torusIncidentLeg (rectangleWireGridSite hfit.le wfit.le a b v) i).val := by
  fin_cases i
  · change torusUpEdge (a + (v.1.val : ZMod L), b + ((v.2.val + 1 : ℕ) : ZMod L) - 1) =
      torusUpEdge (a + (v.1.val : ZMod L), b + (v.2.val : ZMod L))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  · change torusRightEdge (a + ((v.1.val + 1 : ℕ) : ZMod L) - 1, b + (v.2.val : ZMod L)) =
      torusRightEdge (a + (v.1.val : ZMod L), b + (v.2.val : ZMod L))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
  · rfl
  · rfl

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
/-- The virtual bond at a fixed inward depth of a boundary wire. Depth zero is the exposed bond. -/
def rectangleBoundaryWireEdge {h w s : ℕ} (hh : 2 * s ≤ h) (hw : 2 * s ≤ w) :
    RectangleBoundaryLeg h w × Fin (2 * s + 1) → RectangleWireGridEdge h w
  | (.inl (false, y), t) => .inl (⟨t.val, t.isLt.trans_le (Nat.succ_le_succ hw)⟩, y)
  | (.inl (true, y), t) => .inl (⟨w - t.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, y)
  | (.inr (false, x), t) => .inr (x, ⟨t.val, t.isLt.trans_le (Nat.succ_le_succ hh)⟩)
  | (.inr (true, x), t) => .inr (x, ⟨h - t.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
/-- Before the core, the four families of path edges are disjoint, including at corner sites. -/
theorem rectangleBoundaryWireEdge_injective {h w s : ℕ} (hh : 4 * s < h) (hw : 4 * s < w) :
    Function.Injective (rectangleBoundaryWireEdge (show 2 * s ≤ h by omega) (show 2 * s ≤ w by omega)) := by
  rintro ⟨⟨a, y⟩ | ⟨a, x⟩, t⟩ ⟨⟨b, y'⟩ | ⟨b, x'⟩, u⟩ he
  all_goals
    have ht := t.isLt
    have hu := u.isLt
    cases a <;> cases b
    all_goals
      simp only [rectangleBoundaryWireEdge, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he
      first
      | contradiction
      | rcases he with ⟨he₁, he₂⟩
        first
        | have hdepth := congrArg Fin.val he₁
          have htu : t.val = u.val := by dsimp only at hdepth; omega
          obtain rfl : t = u := Fin.ext htu
          subst y'
          rfl
        | have hdepth := congrArg Fin.val he₂
          have htu : t.val = u.val := by dsimp only at hdepth; omega
          obtain rfl : t = u := Fin.ext htu
          subst x'
          rfl
        | have hhx := congrArg Fin.val he₁
          have hhy := congrArg Fin.val he₂
          dsimp only at hhx hhy
          omega


/-- A site at a specified depth of an inward boundary path. -/
def boundaryWireAxisSite {n s : ℕ} (hn : 2 * s ≤ n) (far : Bool) (t : Fin (2 * s)) : Fin n :=
  ⟨if far then n - 1 - t.val else t.val, by have := t.isLt; cases far <;> simp <;> omega⟩

theorem boundaryWirePosition_axisSite {n s : ℕ} (hn : 4 * s < n) (far : Bool) (t : Fin (2 * s)) :
    boundaryWirePosition s (boundaryWireAxisSite (show 2 * s ≤ n by omega) far t) = some (far, t) := by
  unfold boundaryWirePosition boundaryWireAxisSite
  cases far
  · simp only [Bool.false_eq_true, ite_false, dite_eq_left t.isLt]
  · simp only [ite_true]
    have ht := t.isLt
    rw [dite_eq_right (show ¬ n - 1 - t.val < 2 * s by omega),
      dite_eq_left (show n - 1 - (n - 1 - t.val) < 2 * s by omega)]
    congr 2
    apply Fin.ext
    dsimp only
    omega

/-- Native port number of the incoming edge of a boundary path. -/
def boundaryWireInputPort {h w : ℕ} : RectangleBoundaryLeg h w → Fin 4
  | .inl (false, _) => 3
  | .inl (true, _) => 1
  | .inr (false, _) => 2
  | .inr (true, _) => 0

/-- Native port number of the outgoing edge of a boundary path. -/
def boundaryWireOutputPort {h w : ℕ} : RectangleBoundaryLeg h w → Fin 4
  | .inl (false, _) => 1
  | .inl (true, _) => 3
  | .inr (false, _) => 0
  | .inr (true, _) => 2

/-- The sites of each boundary path proceeding into the rectangle. -/
def rectangleBoundaryWireSite {h w s : ℕ} (hh : 2 * s ≤ h) (hw : 2 * s ≤ w)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s)) : Fin w × Fin h :=
  match e with
  | .inl (far, y) => (boundaryWireAxisSite hw far t, y)
  | .inr (far, x) => (x, boundaryWireAxisSite hh far t)

theorem rectangleBoundaryWireEdge_incoming {h w s : ℕ} (hh : 2 * s ≤ h) (hw : 2 * s ≤ w)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s)) :
    rectangleWireGridPort (rectangleBoundaryWireSite hh hw e t) (boundaryWireInputPort e) =
      rectangleBoundaryWireEdge hh hw (e, t.castSucc) := by
  rcases e with ⟨a, y⟩ | ⟨a, x⟩
  · cases a
    · rfl
    · apply congrArg Sum.inl
      refine Prod.ext ?_ rfl
      apply Fin.ext
      change w - 1 - t.val + 1 = w - t.val
      have := t.isLt
      omega
  · cases a
    · rfl
    · apply congrArg Sum.inr
      refine Prod.ext rfl ?_
      apply Fin.ext
      change h - 1 - t.val + 1 = h - t.val
      have := t.isLt
      omega

theorem rectangleBoundaryWireEdge_outgoing {h w s : ℕ} (hh : 2 * s ≤ h) (hw : 2 * s ≤ w)
    (e : RectangleBoundaryLeg h w) (t : Fin (2 * s)) :
    rectangleWireGridPort (rectangleBoundaryWireSite hh hw e t) (boundaryWireOutputPort e) =
      rectangleBoundaryWireEdge hh hw (e, t.succ) := by
  rcases e with ⟨a, y⟩ | ⟨a, x⟩
  · cases a
    · rfl
    · apply congrArg Sum.inl
      refine Prod.ext ?_ rfl
      apply Fin.ext
      change w - 1 - t.val = w - (t.val + 1)
      omega
  · cases a
    · rfl
    · apply congrArg Sum.inr
      refine Prod.ext rfl ?_
      apply Fin.ext
      change h - 1 - t.val = h - (t.val + 1)
      omega

/-- The consecutive bonds of a boundary path enter and leave the intended native site ports. -/
theorem rectangleBoundaryWireEdge_nativePorts {h w s : ℕ}
    (hfit : h < L) (wfit : w < L) (a b : ZMod L)
    (hh : 2 * s ≤ h) (hw : 2 * s ≤ w) (e : RectangleBoundaryLeg h w) (t : Fin (2 * s)) :
    let v := rectangleWireGridSite hfit.le wfit.le a b (rectangleBoundaryWireSite hh hw e t)
    (torusIncidentLeg v (boundaryWireInputPort e)).val =
        rectangleWireGridEdge hfit wfit a b (rectangleBoundaryWireEdge hh hw (e, t.castSucc)) ∧
      (torusIncidentLeg v (boundaryWireOutputPort e)).val =
        rectangleWireGridEdge hfit wfit a b (rectangleBoundaryWireEdge hh hw (e, t.succ)) := by
  dsimp only
  rw [← rectangleWireGridEdge_ports hfit wfit, ← rectangleWireGridEdge_ports hfit wfit,
    rectangleBoundaryWireEdge_incoming, rectangleBoundaryWireEdge_outgoing]
  exact ⟨rfl, rfl⟩


private theorem rectangleBoundaryClockwiseEquiv_apply_val {h w : ℕ} (e : RectangleBoundaryLeg h w) :
    (rectangleBoundaryClockwiseEquiv h w e).val =
      match e with
      | .inl (false, y) => 2 * w + h + y.val
      | .inl (true, y) => w + h - 1 - y.val
      | .inr (false, x) => 2 * w + h - 1 - x.val
      | .inr (true, x) => x.val := by
  rcases e with ⟨a, _⟩ | ⟨a, _⟩ <;> cases a <;> rfl

/-- At depth zero the path carries its native exposed boundary bond. -/
theorem rectangleBoundaryWireEdge_outer {a b h w s : ℕ}
    (hh : 2 * s ≤ h) (hw : 2 * s ≤ w) (hpos : 0 < h) (wpos : 0 < w)
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (e : RectangleBoundaryLeg h w) :
    rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)
        (rectangleBoundaryWireEdge hh hw (e, 0)) =
      (nativeRectangleBoundaryLegEquiv a b h w wpos hpos hx hy wfit hfit e).val := by
  change torusEdgeEquiv (rectangleWireGridEdgeCode (a : ZMod L) (b : ZMod L)
      (rectangleBoundaryWireEdge hh hw (e, 0))) =
    torusEdgeEquiv (torusRectanglePerimeterCode a b w h (rectangleBoundaryClockwiseEquiv h w e))
  congr 1
  unfold torusRectanglePerimeterCode
  rw [rectangleBoundaryClockwiseEquiv_apply_val]
  rcases e with ⟨far, y⟩ | ⟨far, x⟩
  · have hY := y.isLt
    cases far
    · simp only [rectangleBoundaryWireEdge, rectangleWireGridEdgeCode, Fin.val_zero,
        Nat.cast_zero, add_zero]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left, Nat.cast_add]
    · have hval : w + h - 1 - (w + h - 1 - y.val) = y.val := by omega
      simp only [rectangleBoundaryWireEdge, rectangleWireGridEdgeCode, Fin.val_zero, Nat.sub_zero]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hval, Nat.cast_add _ y.val,
        Nat.cast_sub (by omega : 1 ≤ a + w), Nat.cast_add, Nat.cast_one]
  · have hX := x.isLt
    cases far
    · have hval : 2 * w + h - 1 - (2 * w + h - 1 - x.val) = x.val := by omega
      simp only [rectangleBoundaryWireEdge, rectangleWireGridEdgeCode, Fin.val_zero,
        Nat.cast_zero, add_zero]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hval, Nat.cast_add]
    · simp only [rectangleBoundaryWireEdge, rectangleWireGridEdgeCode, Fin.val_zero, Nat.sub_zero]
      rw [ite_eq_left hX, Nat.cast_add _ x.val, Nat.cast_sub (by omega : 1 ≤ b + h),
        Nat.cast_add, Nat.cast_one]

/-- The only exposed grid edges are the outermost bonds of the boundary paths. -/
theorem rectangleWireGridEdge_boundary_iff_outer {a b h w s : ℕ}
    (hh : 2 * s ≤ h) (hw : 2 * s ≤ w) (hpos : 0 < h) (wpos : 0 < w)
    (hx : a + w ≤ L) (hy : b + h ≤ L) (hfit : h < L) (wfit : w < L)
    (e : RectangleWireGridEdge h w) :
    IsRegionBoundaryEdge (torusContiguousRectangle a b w h)
        (rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L) e) ↔
      ∃ b : RectangleBoundaryLeg h w, e = rectangleBoundaryWireEdge hh hw (b, 0) := by
  let E := nativeRectangleBoundaryLegEquiv a b h w wpos hpos hx hy wfit hfit
  constructor
  · intro he
    obtain ⟨f, hf⟩ := E.surjective ⟨rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L) e, he⟩
    refine ⟨f, (rectangleWireGridEdge hfit wfit (a : ZMod L) (b : ZMod L)).injective ?_⟩
    rw [rectangleBoundaryWireEdge_outer hh hw hpos wpos hx hy]
    exact (congrArg Subtype.val hf).symm
  · rintro ⟨f, rfl⟩
    rw [rectangleBoundaryWireEdge_outer hh hw hpos wpos hx hy]
    exact (E f).property

end PEPSProofs.GaugeGrouping
