import PEPSProofs.ReadoutContourCountSeams
import PEPSProofs.ReadoutContourCountTreeLift

/-! Lift connected torus supports into the integer square lattice, preserving
every edge away from the two chosen seams. -/

open ManyBody (Edge)
open TNLean.PEPS (TorusVertex torusGraph torusGraphSeamCut torusRightEdge torusUpEdge
  torusGraph_adj torusHorizontalNeighbor torusVerticalNeighbor
  torusGraph_adj_right torusGraph_adj_up regularDirectedTransport
  regularDirectedTransport_of_lt regularDirectedTransport_of_gt)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

private abbrev Tile := TorusVertex L L
private abbrev Point := ℤ × ℤ

private def right (v : Tile (L := L)) : Tile (L := L) := (v.1 + 1, v.2)
private def up (v : Tile (L := L)) : Tile (L := L) := (v.1, v.2 + 1)

private def step (a b : Tile (L := L)) : Point :=
  if a.2 = b.2 then
    if a.1 + 1 = b.1 then (1, 0) else (-1, 0)
  else if a.2 + 1 = b.2 then (0, 1) else (0, -1)

omit [Fact (1 < L)] [NeZero L] in
private theorem two_ne_zero_torus : (2 : ZMod L) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 L).mp h
  have hl : 2 < L := Fact.out
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

omit [NeZero L] [Fact (1 < L)] [Fact (2 < L)] in
private theorem step_right (v : Tile (L := L)) : step v (right v) = (1, 0) := by
  simp [step, right]

omit [Fact (1 < L)] [NeZero L] in
private theorem step_left (v : Tile (L := L)) : step (right v) v = (-1, 0) := by
  have h : v.1 + 1 + 1 ≠ v.1 := by
    intro e
    apply two_ne_zero_torus (L := L)
    linear_combination e
  simp [step, right, h]

omit [Fact (2 < L)] [NeZero L] in
private theorem step_up (v : Tile (L := L)) : step v (up v) = (0, 1) := by
  have h : v.2 ≠ v.2 + 1 := fun e ↦ (one_ne_zero (α := ZMod L)) (add_eq_left.mp e.symm)
  simp [step, up, h]

omit [NeZero L] in
private theorem step_down (v : Tile (L := L)) : step (up v) v = (0, -1) := by
  have h : v.2 + 1 ≠ v.2 := fun e ↦ (one_ne_zero (α := ZMod L)) (add_eq_left.mp e)
  have h' : v.2 + 1 + 1 ≠ v.2 := by
    intro e
    apply two_ne_zero_torus (L := L)
    linear_combination e
  simp [step, up, h, h']

omit [Fact (2 < L)] in
private theorem adj_cases {a b : Tile (L := L)} (e : (torusGraph L L).Adj a b) :
    b = right a ∨ a = right b ∨ b = up a ∨ a = up b := by
  rw [torusGraph_adj] at e
  rcases e with ⟨h₂, h₁ | h₁⟩ | ⟨h₁, h₂ | h₂⟩
  · exact Or.inl (Prod.ext h₁.symm h₂.symm)
  · exact Or.inr (Or.inl (Prod.ext h₁.symm h₂))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext h₁.symm h₂.symm)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext h₁ h₂.symm)))

private theorem step_swap {a b : Tile (L := L)} (e : (torusGraph L L).Adj a b) : step b a = -step a b := by
  rcases adj_cases e with rfl | rfl | rfl | rfl <;>
    simp only [step_right, step_left, step_up, step_down] <;> decide

def integerTorusProjection (p : Point) : Tile (L := L) := ((p.1 : ZMod L), (p.2 : ZMod L))

omit [Fact (1 < L)] [Fact (2 < L)] [NeZero L] in
private theorem π_sub (a b : Point) : integerTorusProjection (L := L) (a - b) = integerTorusProjection a - integerTorusProjection b := by
  ext <;> simp [integerTorusProjection, Prod.sub_def]

private theorem π_step {a b : Tile (L := L)} (e : (torusGraph L L).Adj a b) : integerTorusProjection (step a b) = b - a := by
  rcases adj_cases e with rfl | rfl | rfl | rfl <;>
    simp only [step_right, step_left, step_up, step_down] <;>
    simp [integerTorusProjection, right, up, Prod.sub_def, add_sub_cancel_left,
      show ∀ z : ZMod L, z - (z + 1) = -1 by intro z; ring]

omit [Fact (2 < L)] in
private theorem val_shift_right (x c : ZMod L) (h : x + 1 ≠ c) :
    (x + 1 - c).val = (x - c).val + 1 := by
  have hlt : (x - c).val + 1 < L := by
    by_contra! hle
    have hEq : (x - c).val + 1 = L := by
      have := (x - c).val_lt
      omega
    have hc := congrArg (fun v : ℕ ↦ (v : ZMod L)) hEq
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] at hc
    exact h (by linear_combination hc)
  rw [show x + 1 - c = x - c + 1 by ring, ZMod.val_add_of_lt (by simpa [ZMod.val_one] using hlt),
    ZMod.val_one]

private def boxCoords (c r : ZMod L) (a : Tile (L := L)) : Point :=
  (↑(a.1 - c).val, ↑(a.2 - r).val)

omit [Fact (2 < L)] in
private theorem boxCoords_right (c r : ZMod L) (a : Tile (L := L)) (h : a.1 + 1 ≠ c) :
    boxCoords c r (right a) - boxCoords c r a = step a (right a) := by
  rw [step_right]
  simp [boxCoords, right, Prod.sub_def, val_shift_right a.1 c h]

omit [Fact (2 < L)] in
private theorem boxCoords_up (c r : ZMod L) (a : Tile (L := L)) (h : a.2 + 1 ≠ r) :
    boxCoords c r (up a) - boxCoords c r a = step a (up a) := by
  rw [step_up]
  simp [boxCoords, up, Prod.sub_def, val_shift_right a.2 r h]

private theorem edge_swap {W : Type*} [LinearOrder W] {G : SimpleGraph W} {a b : W} (e : G.Adj a b) :
    Edge.ofAdj e = Edge.ofAdj e.symm :=
  Edge.ofAdj_eq_ofAdj e e.symm (Or.inr ⟨rfl, rfl⟩)

private theorem boxCoords_off_seam (c r : ZMod L) {a b : Tile (L := L)}
    (e : (torusGraph L L).Adj a b)
    (he : Edge.ofAdj e ∉ torusGraphSeamCut c r) : boxCoords c r b - boxCoords c r a = step a b := by
  rcases adj_cases e with rfl | rfl | rfl | rfl
  · exact boxCoords_right c r a fun h ↦ he (TNLean.PEPS.torusRightEdge_mem_graphSeamCut c r a |>.mpr h)
  · have hn : b.1 + 1 ≠ c := fun h ↦ he (by
      rw [edge_swap e]
      exact TNLean.PEPS.torusRightEdge_mem_graphSeamCut c r b |>.mpr h)
    rw [step_swap e.symm, ← boxCoords_right c r b hn, neg_sub]
  · exact boxCoords_up c r a fun h ↦ he (TNLean.PEPS.torusUpEdge_mem_graphSeamCut c r a |>.mpr h)
  · have hn : b.2 + 1 ≠ r := fun h ↦ he (by
      rw [edge_swap e]
      exact TNLean.PEPS.torusUpEdge_mem_graphSeamCut c r b |>.mpr h)
    rw [step_swap e.symm, ← boxCoords_up c r b hn, neg_sub]


/-- The four-neighbor graph on the integer plane. -/
def integerSquareGraph : SimpleGraph Point where
  Adj a b := (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
    (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2))
  symm := ⟨by
    intro a b
    rintro (⟨h, h₁ | h₁⟩ | ⟨h, h₂ | h₂⟩)
    · exact Or.inl ⟨h.symm, Or.inr h₁⟩
    · exact Or.inl ⟨h.symm, Or.inl h₁⟩
    · exact Or.inr ⟨h.symm, Or.inr h₂⟩
    · exact Or.inr ⟨h.symm, Or.inl h₂⟩⟩
  loopless := ⟨by intro x; rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> omega⟩

private theorem step_is_grid_edge {a b : Tile (L := L)} (h : (torusGraph L L).Adj a b)
    {p q : Point} (he : q - p = step a b) : integerSquareGraph.Adj p q := by
  rcases adj_cases h with rfl | rfl | rfl | rfl <;>
    simp only [step_right, step_left, step_up, step_down] at he
  all_goals
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only [Prod.sub_def] at h₁ h₂
    change (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
      (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2))
    omega

private def seamFreeGraph (S : Finset (Tile (L := L))) (c r : ZMod L) : SimpleGraph S where
  Adj a b := ∃ e : (torusGraph L L).Adj a.val b.val, Edge.ofAdj e ∉ torusGraphSeamCut c r
  symm := ⟨by
    intro a b
    rintro ⟨e, he⟩
    exact ⟨e.symm, fun h ↦ he ((edge_swap e).symm ▸ h)⟩⟩
  loopless := ⟨fun a h ↦ (torusGraph L L).irrefl h.choose⟩

private theorem step_directed (S : Finset (Tile (L := L))) {a b : S}
    (e : ((torusGraph L L).induce (S : Set (Tile (L := L)))).Adj a b) :
    regularDirectedTransport
      (fun f : Edge ((torusGraph L L).induce (S : Set (Tile (L := L)))) ↦
        Multiplicative.ofAdd (step f.val.1.val f.val.2.val)) e =
          Multiplicative.ofAdd (step a.val b.val) := by
  rcases lt_or_gt_of_ne e.ne with h | h
  · rw [regularDirectedTransport_of_lt _ e h]
  · rw [regularDirectedTransport_of_gt _ e h]
    have he : (torusGraph L L).Adj a.val b.val := e
    change Multiplicative.ofAdd (-step b.val a.val) = _
    rw [step_swap he, neg_neg]

omit [Fact (1 < L)] [Fact (2 < L)] [NeZero L] in
private theorem π_add (a b : Point) : integerTorusProjection (L := L) (a + b) = integerTorusProjection a + integerTorusProjection b := by
  ext <;> simp [integerTorusProjection, Prod.add_def]

omit [Fact (1 < L)] [Fact (2 < L)] in
private theorem π_boxCoords (c r : ZMod L) (a : Tile (L := L)) : integerTorusProjection (boxCoords c r a) = a - (c, r) := by
  ext <;> simp [integerTorusProjection, boxCoords, Prod.sub_def]

set_option maxHeartbeats 900000 in
/-- A connected torus support has a residue-preserving connected lift into
the plane. Every internal edge off the chosen seams is preserved, so the
only possible lost edges belong to the seam set from the counting lemma. -/
theorem exists_connected_integer_lift (S : Finset (Tile (L := L))) (root : S) (c r : ZMod L)
    (hS : ((torusGraph L L).induce (S : Set (Tile (L := L)))).Connected) :
    ∃ f : S → Point, (∀ a, integerTorusProjection (f a) = a.val) ∧
      (integerSquareGraph.induce (Set.range f)).Connected ∧
      (∀ a b : S, ∀ e : (torusGraph L L).Adj a.val b.val,
        Edge.ofAdj e ∉ torusGraphSeamCut c r → integerSquareGraph.Adj (f a) (f b)) := by
  classical
  let Γ := (torusGraph L L).induce (S : Set (Tile (L := L)))
  let H := seamFreeGraph S c r
  have hH : H ≤ Γ := fun _ _ h ↦ h.choose
  let u := fun e : Edge Γ ↦ Multiplicative.ofAdd (step e.val.1.val e.val.2.val)
  let base := fun a : S ↦ Multiplicative.ofAdd (boxCoords c r a.val)
  have hFlat {a b : S} (e : H.Adj a b) :
      base b * (base a)⁻¹ = regularDirectedTransport u (hH e) := by
    rw [step_directed S (hH e)]
    change Multiplicative.ofAdd (boxCoords c r b.val - boxCoords c r a.val) = _
    rw [boxCoords_off_seam c r e.choose e.choose_spec]
  obtain ⟨T, hT, k, hTree, hRoot, hStep, hRetained⟩ :=
    exists_tree_potential_rejoining hS hH root u base hFlat
  let raw := fun a ↦ Multiplicative.toAdd (k a)
  have hTRaw {a b : S} (e : T.Adj a b) : raw b - raw a = step a.val b.val := by
    have ht := hStep e
    rw [step_directed S (hT e)] at ht
    exact congrArg Multiplicative.toAdd ht
  have hHRaw {a b : S} (e : H.Adj a b) : raw b - raw a = step a.val b.val := by
    have ht := hRetained e
    rw [step_directed S (hH e)] at ht
    exact congrArg Multiplicative.toAdd ht
  let shift : Point := (c.val, r.val)
  let f (a : S) : Point := raw a + shift
  have hShift : integerTorusProjection shift = (c, r) := by
    ext <;> simp [shift, integerTorusProjection]
  have hRootCoords : raw root = boxCoords c r root.val := congrArg Multiplicative.toAdd hRoot
  have hRootπ : integerTorusProjection (f root) = root.val := by
    rw [show f root = raw root + shift by rfl, π_add, hRootCoords, π_boxCoords, hShift, sub_add_cancel]
  have hDifference {a b : S} (e : T.Adj a b) : integerTorusProjection (f b) - integerTorusProjection (f a) = b.val - a.val := by
    rw [← π_sub, show f b - f a = raw b - raw a by dsimp only [f]; abel,
      hTRaw e]
    exact π_step (show (torusGraph L L).Adj a.val b.val from hT e)
  have hfπ (a : S) : integerTorusProjection (f a) = a.val := by
    obtain ⟨p⟩ := hTree.connected.preconnected a root
    clear hRoot hRootCoords
    induction p with
    | nil => exact hRootπ
    | @cons x y z e p ih =>
      have hd := hDifference e
      rw [ih hRootπ] at hd
      exact sub_right_injective hd
  have hGrid {a b : S} (e : T.Adj a b) : integerSquareGraph.Adj (f a) (f b) := by
    apply step_is_grid_edge (show (torusGraph L L).Adj a.val b.val from hT e)
    rw [show f b - f a = raw b - raw a by dsimp only [f]; abel, hTRaw e]
  let transport : T →g integerSquareGraph.induce (Set.range f) :=
    ⟨fun a ↦ ⟨f a, ⟨a, rfl⟩⟩, fun {_ _} e ↦ hGrid e⟩
  have hSurj : Function.Surjective transport := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    exact ⟨a, rfl⟩
  refine ⟨f, hfπ, hTree.connected.map transport hSurj, ?_⟩
  intro a b e he
  apply step_is_grid_edge e
  rw [show f b - f a = raw b - raw a by dsimp only [f]; abel]
  exact hHRaw ⟨e, he⟩


omit [Fact (2 < L)] in
/-- Integer square-lattice edges project to actual torus edges. -/
theorem integerSquareGraph_adj_projection {a b : ℤ × ℤ} (e : integerSquareGraph.Adj a b) :
    (torusGraph L L).Adj (integerTorusProjection a) (integerTorusProjection b) := by
  rw [torusGraph_adj]
  change (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
    (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) at e
  rcases e with ⟨h, he | he⟩ | ⟨h, he | he⟩
  · apply Or.inl
    refine ⟨congrArg (fun z : ℤ ↦ (z : ZMod L)) h, Or.inl ?_⟩
    simpa [integerTorusProjection] using congrArg (fun z : ℤ ↦ (z : ZMod L)) he
  · apply Or.inl
    refine ⟨congrArg (fun z : ℤ ↦ (z : ZMod L)) h, Or.inr ?_⟩
    simpa [integerTorusProjection] using congrArg (fun z : ℤ ↦ (z : ZMod L)) he
  · apply Or.inr
    refine ⟨congrArg (fun z : ℤ ↦ (z : ZMod L)) h, Or.inl ?_⟩
    simpa [integerTorusProjection] using congrArg (fun z : ℤ ↦ (z : ZMod L)) he
  · apply Or.inr
    refine ⟨congrArg (fun z : ℤ ↦ (z : ZMod L)) h, Or.inr ?_⟩
    simpa [integerTorusProjection] using congrArg (fun z : ℤ ↦ (z : ZMod L)) he

/-- Internal torus edges whose lifted endpoints fail to be neighbors. -/
noncomputable def lostIntegerLiftEdges (S : Finset (Tile (L := L))) (f : S → ℤ × ℤ) :
    Finset (Edge (torusGraph L L)) := by
  classical
  exact Finset.univ.filter fun e ↦
    ∃ ha : e.val.1 ∈ S, ∃ hb : e.val.2 ∈ S, ¬integerSquareGraph.Adj (f ⟨_, ha⟩) (f ⟨_, hb⟩)

/-- The opening step for the rooted torus contour estimate. A connected
support has a connected integer lift with the same residues and at most
2|S|/L lost internal edges. -/
theorem exists_sparse_integer_lift (S : Finset (TorusVertex L L)) (root : S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) :
    ∃ f : S → ℤ × ℤ, (∀ a, integerTorusProjection (f a) = a.val) ∧
      (integerSquareGraph.induce (Set.range f)).Connected ∧
      (lostIntegerLiftEdges S f).card * L ≤ 2 * S.card := by
  classical
  obtain ⟨c, r, hCount⟩ := exists_sparse_internalSeamEdges S
  obtain ⟨f, hProjection, hConn, hPreserve⟩ := exists_connected_integer_lift S root c r hS
  refine ⟨f, hProjection, hConn, (Nat.mul_le_mul_right L (Finset.card_le_card ?_)).trans hCount⟩
  intro e he
  obtain ⟨ha, hb, hLost⟩ := (Finset.mem_filter.mp he).2
  have hEdge : Edge.ofAdj e.property.2 = e := by
    rw [Edge.ofAdj_of_lt _ e.property.1]
  have hSeam : e ∈ torusGraphSeamCut c r := by
    by_contra hn
    exact hLost (hPreserve ⟨_, ha⟩ ⟨_, hb⟩ e.property.2 (fun h ↦ hn (hEdge ▸ h)))
  exact Finset.mem_filter.mpr ⟨hSeam, ha, hb⟩


theorem integerSquareGraph_adj_translate (a b t : ℤ × ℤ) :
    integerSquareGraph.Adj (a + t) (b + t) ↔ integerSquareGraph.Adj a b := by
  simp only [integerSquareGraph, Prod.add_def]
  omega

/-- The root can be anchored at any point with the prescribed residue.
Projection still recovers the original torus support from the planar set. -/
theorem exists_anchored_sparse_integer_lift (S : Finset (TorusVertex L L)) (root : S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    (origin : ℤ × ℤ) (horigin : integerTorusProjection origin = root.val) :
    ∃ f : S → ℤ × ℤ, f root = origin ∧ (∀ a, integerTorusProjection (f a) = a.val) ∧
      (integerSquareGraph.induce (Set.range f)).Connected ∧
      (lostIntegerLiftEdges S f).card * L ≤ 2 * S.card := by
  obtain ⟨f, hProjection, hConnected, hLost⟩ := exists_sparse_integer_lift S root hS
  let t := origin - f root
  let g := fun a ↦ f a + t
  have hπ : integerTorusProjection t = (0 : TorusVertex L L) := by
    rw [show t = origin - f root by rfl, π_sub, horigin, hProjection, sub_self]
  have hProj (a : S) : integerTorusProjection (g a) = a.val := by
    simp [g, π_add, hProjection, hπ]
  let transport : integerSquareGraph.induce (Set.range f) →g integerSquareGraph.induce (Set.range g) := by
    refine ⟨fun p ↦ ⟨p.val + t, ?_⟩, fun {_ _} e ↦ (integerSquareGraph_adj_translate _ _ t).mpr e⟩
    obtain ⟨a, ha⟩ := p.property
    exact ⟨a, congrArg (· + t) ha⟩
  have hMapped : Function.Surjective transport := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    exact ⟨⟨f a, ⟨a, rfl⟩⟩, rfl⟩
  have hSame : lostIntegerLiftEdges S g = lostIntegerLiftEdges S f := by
    ext e
    simp [lostIntegerLiftEdges, g, integerSquareGraph_adj_translate]
  refine ⟨g, ?_, hProj, hConnected.map transport hMapped, ?_⟩
  · dsimp only [g, t]
    abel
  · rwa [hSame]


/-- Rooted connected torus supports of a given size. -/
abbrev RootedTorusSupport (root : TorusVertex L L) (n : ℕ) :=
  {S : Finset (TorusVertex L L) // root ∈ S ∧ S.card = n ∧
    ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected}

/-- The map into rooted planar supports in the manuscript's contour
estimate is injective. Each chosen lift has the prescribed size and
can lose only the sparse seam edges. -/
theorem exists_injective_torus_lift (root : TorusVertex L L) (n : ℕ) :
    ∃ encode : RootedTorusSupport root n → Finset (ℤ × ℤ),
      Function.Injective encode ∧
      ∀ S, (↑root.1.val, ↑root.2.val) ∈ encode S ∧ (encode S).card = n ∧
        (integerSquareGraph.induce (encode S : Set (ℤ × ℤ))).Connected ∧
        ∃ f : S.val → ℤ × ℤ, encode S = Finset.univ.image f ∧
          (∀ a, integerTorusProjection (f a) = a.val) ∧
          (lostIntegerLiftEdges S.val f).card * L ≤ 2 * n := by
  classical
  let o : ℤ × ℤ := (root.1.val, root.2.val)
  have ho : integerTorusProjection o = root := by
    ext <;> simp [o, integerTorusProjection]
  have chosen (S : RootedTorusSupport root n) :=
    exists_anchored_sparse_integer_lift S.val ⟨root, S.property.1⟩ S.property.2.2 o ho
  choose f hRoot hProj hConnected hLost using chosen
  let encode (S : RootedTorusSupport root n) : Finset (ℤ × ℤ) := Finset.univ.image (f S)
  have hInverse (S : RootedTorusSupport root n) :
      (encode S).image (integerTorusProjection (L := L)) = S.val := by
    ext u
    constructor
    · rintro hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      rw [hProj]
      exact v.property
    · intro hu
      refine Finset.mem_image.mpr ⟨f S ⟨u, hu⟩, ?_, hProj S ⟨u, hu⟩⟩
      exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
  refine ⟨encode, ?_, fun S ↦ ?_⟩
  · intro S T h
    apply Subtype.ext
    rw [← hInverse S, h, hInverse T]
  · have hInj : Function.Injective (f S) := fun a b h ↦
      Subtype.ext ((hProj S a).symm.trans ((congrArg integerTorusProjection h).trans (hProj S b)))
    have hRootMem : o ∈ encode S := by
      exact Finset.mem_image.mpr ⟨⟨root, S.property.1⟩, Finset.mem_univ _, hRoot S⟩
    have hCard : (encode S).card = n := by
      change (Finset.univ.image (f S)).card = n
      rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_coe, S.property.2.1]
    have hSet : (encode S : Set (ℤ × ℤ)) = Set.range (f S) := by
      ext z
      simp [encode]
    have hConn : (integerSquareGraph.induce (encode S : Set (ℤ × ℤ))).Connected :=
      hSet.symm ▸ hConnected S
    have hCharge : (lostIntegerLiftEdges S.val (f S)).card * L ≤ 2 * n := by
      simpa only [S.property.2.1] using hLost S
    exact ⟨hRootMem, hCard, hConn, f S, rfl, hProj S, hCharge⟩

end PEPSProofs.ReadoutBorn
