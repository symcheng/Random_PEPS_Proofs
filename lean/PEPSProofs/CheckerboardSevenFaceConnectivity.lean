import PEPSProofs.CheckerboardSevenSupportGeometry
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The three square-selection rules in the bond-seven growth argument
produce a connected set of anchors for any connected occupied support.
Adjacency of anchors is a shared-side step on the torus. -/

namespace PEPSProofs.ReadoutBorn

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ}

local notation "V₇" => TorusVertex L L

private def right (v : V₇) : V₇ := (v.1 + 1, v.2)
private def up (v : V₇) : V₇ := (v.1, v.2 + 1)
private def left (v : V₇) : V₇ := (v.1 - 1, v.2)
private def down (v : V₇) : V₇ := (v.1, v.2 - 1)

private theorem right_left (v : V₇) : right (left v) = v := by
  exact Prod.ext (sub_add_cancel _ _) rfl

private theorem up_down (v : V₇) : up (down v) = v := by
  exact Prod.ext rfl (sub_add_cancel _ _)

private theorem left_right (v : V₇) : left (right v) = v := by
  exact Prod.ext (add_sub_cancel_right _ _) rfl

private theorem down_up (v : V₇) : down (up v) = v := by
  exact Prod.ext rfl (add_sub_cancel_right _ _)

variable [NeZero L] [Fact (1 < L)]

private theorem adj_right (v : V₇) : (torusGraph L L).Adj v (right v) :=
  TNLean.PEPS.torusGraph_adj_right v.1 v.2

private theorem adj_up (v : V₇) : (torusGraph L L).Adj v (up v) :=
  TNLean.PEPS.torusGraph_adj_up v.1 v.2

omit [Fact (1 < L)] in
private theorem mem_selectedFaces (S : Finset (V₇)) (a : V₇) :
    a ∈ checkerboardSevenSelectedFaces S ↔
      (a ∈ S ∧ right a ∈ S) ∨ (a ∈ S ∧ up a ∈ S) ∨
        (up a ∈ S ∧ right (up a) ∈ S ∧ right a ∈ S) := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private abbrev faceGraph (S : Finset (V₇)) :=
  (torusGraph L L).induce (checkerboardSevenSelectedFaces S : Set V₇)

private def FaceReach (S : Finset (V₇)) (a b : V₇) : Prop :=
  ∃ (ha : a ∈ checkerboardSevenSelectedFaces S) (hb : b ∈ checkerboardSevenSelectedFaces S),
    (faceGraph S).Reachable ⟨a, ha⟩ ⟨b, hb⟩

private theorem faceReach_refl {S : Finset (V₇)} {a : V₇}
    (ha : a ∈ checkerboardSevenSelectedFaces S) : FaceReach S a a :=
  ⟨ha, ha, SimpleGraph.Reachable.rfl⟩

private theorem faceReach_adj {S : Finset (V₇)} {a b : V₇}
    (ha : a ∈ checkerboardSevenSelectedFaces S) (hb : b ∈ checkerboardSevenSelectedFaces S)
    (h : (torusGraph L L).Adj a b) : FaceReach S a b :=
  ⟨ha, hb, SimpleGraph.Adj.reachable (G := faceGraph S) h⟩

private theorem FaceReach.symm {S : Finset (V₇)} {a b : V₇}
    (h : FaceReach S a b) : FaceReach S b a := by
  obtain ⟨ha, hb, p⟩ := h
  exact ⟨hb, ha, p.symm⟩

private theorem FaceReach.trans {S : Finset (V₇)} {a b c : V₇}
    (h : FaceReach S a b) (k : FaceReach S b c) : FaceReach S a c := by
  obtain ⟨ha, _, p⟩ := h
  obtain ⟨_, hc, q⟩ := k
  exact ⟨ha, hc, p.trans q⟩

/-- Square anchors contributed by occupied edges incident to a vertex.
The anchor always comes from the bottom or left side of the square. -/
private def EdgeAnchor (S : Finset (V₇)) (v a : V₇) : Prop :=
  (a = v ∧ (right v ∈ S ∨ up v ∈ S)) ∨ (a = left v ∧ left v ∈ S) ∨
    (a = down v ∧ down v ∈ S)

omit [Fact (1 < L)] in
private theorem EdgeAnchor.selected {S : Finset (V₇)} {v a : V₇}
    (hv : v ∈ S) (h : EdgeAnchor S v a) : a ∈ checkerboardSevenSelectedFaces S := by
  apply (mem_selectedFaces S a).2
  rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨hv, h⟩
  · exact Or.inr (Or.inl ⟨hv, h⟩)
  · exact Or.inl ⟨h, by rwa [right_left]⟩
  · exact Or.inr (Or.inl ⟨h, by rwa [up_down]⟩)

/-- The extra square bridges the west and south anchors when both
correspond to occupied edges incident to the same vertex. -/
private theorem west_south_bridge {S : Finset (V₇)} {v : V₇}
    (hv : v ∈ S) (hw : left v ∈ S) (hs : down v ∈ S) :
    FaceReach S (left v) (down v) := by
  let a := left (down v)
  have hu : up a = left v := Prod.ext rfl (sub_add_cancel _ _)
  have hr : right a = down v := right_left _
  have hc : right (up a) = v := by rw [hu, right_left]
  have ha : a ∈ checkerboardSevenSelectedFaces S :=
    (mem_selectedFaces S a).2 (Or.inr (Or.inr ⟨hu.symm ▸ hw, hc.symm ▸ hv, hr.symm ▸ hs⟩))
  have hw' : left v ∈ checkerboardSevenSelectedFaces S :=
    EdgeAnchor.selected hv (Or.inr (Or.inl ⟨rfl, hw⟩))
  have hs' : down v ∈ checkerboardSevenSelectedFaces S :=
    EdgeAnchor.selected hv (Or.inr (Or.inr ⟨rfl, hs⟩))
  have hwa : FaceReach S a (left v) := faceReach_adj ha hw' (by simpa only [hu] using adj_up a)
  have hsa : FaceReach S a (down v) := faceReach_adj ha hs' (by simpa only [hr] using adj_right a)
  exact hwa.symm.trans hsa

private theorem edgeAnchor_reach {S : Finset (V₇)} {v a b : V₇}
    (hv : v ∈ S) (ha : EdgeAnchor S v a) (hb : EdgeAnchor S v b) : FaceReach S a b := by
  have ha' := ha.selected hv
  have hb' := hb.selected hv
  have hW : (torusGraph L L).Adj (left v) v := by
    simpa only [right_left] using adj_right (left v)
  have hS : (torusGraph L L).Adj (down v) v := by
    simpa only [up_down] using adj_up (down v)
  rcases ha with ⟨rfl, _⟩ | ⟨rfl, hw⟩ | ⟨rfl, hs⟩ <;>
    rcases hb with ⟨rfl, _⟩ | ⟨rfl, hw'⟩ | ⟨rfl, hs'⟩
  · exact faceReach_refl ha'
  · exact faceReach_adj ha' hb' hW.symm
  · exact faceReach_adj ha' hb' hS.symm
  · exact faceReach_adj ha' hb' hW
  · exact faceReach_refl ha'
  · exact west_south_bridge hv hw hs'
  · exact faceReach_adj ha' hb' hS
  · exact (west_south_bridge hv hw' hs).symm
  · exact faceReach_refl ha'

private theorem occupied_edge_anchor {S : Finset V₇} {u v : V₇}
    (hu : u ∈ S) (hv : v ∈ S) (h : (torusGraph L L).Adj u v) :
    ∃ a, EdgeAnchor S u a ∧ EdgeAnchor S v a := by
  have horizontal (x : V₇) (hx : x ∈ S) (hr : right x ∈ S) :
      ∃ a, EdgeAnchor S x a ∧ EdgeAnchor S (right x) a :=
    ⟨x, Or.inl ⟨rfl, Or.inl hr⟩,
      Or.inr (Or.inl ⟨(left_right x).symm, by rwa [left_right]⟩)⟩
  have vertical (x : V₇) (hx : x ∈ S) (hu : up x ∈ S) :
      ∃ a, EdgeAnchor S x a ∧ EdgeAnchor S (up x) a :=
    ⟨x, Or.inl ⟨rfl, Or.inr hu⟩,
      Or.inr (Or.inr ⟨(down_up x).symm, by rwa [down_up]⟩)⟩
  rw [TNLean.PEPS.torusGraph_adj, TNLean.PEPS.torusHorizontalNeighbor,
    TNLean.PEPS.torusVerticalNeighbor] at h
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have he : right u = v := Prod.ext hx hy
    subst v
    exact horizontal u hu hv
  · have he : right v = u := Prod.ext hx hy.symm
    subst u
    obtain ⟨a, ha, hb⟩ := horizontal v hv hu
    exact ⟨a, hb, ha⟩
  · have he : up u = v := Prod.ext hx hy
    subst v
    exact vertical u hu hv
  · have he : up v = u := Prod.ext hx.symm hy
    subst u
    obtain ⟨a, ha, hb⟩ := vertical v hv hu
    exact ⟨a, hb, ha⟩

private theorem selected_face_attaches {S : Finset V₇} {a : V₇}
    (ha : a ∈ checkerboardSevenSelectedFaces S) :
    ∃ v ∈ S, ∃ b, EdgeAnchor S v b ∧ FaceReach S a b := by
  rcases (mem_selectedFaces S a).mp ha with ⟨hv, hr⟩ | ⟨hv, hu⟩ | ⟨hu, hc, _⟩
  · exact ⟨a, hv, a, Or.inl ⟨rfl, Or.inl hr⟩, faceReach_refl ha⟩
  · exact ⟨a, hv, a, Or.inl ⟨rfl, Or.inr hu⟩, faceReach_refl ha⟩
  · have hAnchor : EdgeAnchor S (up a) (up a) := Or.inl ⟨rfl, Or.inl hc⟩
    exact ⟨up a, hu, up a, hAnchor, faceReach_adj ha (hAnchor.selected hu) (adj_up a)⟩

private theorem occupied_walk_anchors {S : Finset V₇} {u v : (S : Set V₇)}
    (p : ((torusGraph L L).induce (S : Set V₇)).Walk u v) :
    ∀ a b, EdgeAnchor S u.val a → EdgeAnchor S v.val b → FaceReach S a b := by
  induction p with
  | @nil v => exact fun _ _ ha hb ↦ edgeAnchor_reach v.prop ha hb
  | @cons current next last step rest ih =>
    intro a b ha hb
    obtain ⟨c, hCurrent, hNext⟩ := occupied_edge_anchor current.prop next.prop step
    exact (edgeAnchor_reach current.prop ha hCurrent).trans (ih c b hNext hb)

/-- Every two selected square anchors are connected by shared-side
steps through selected squares. The support connectivity is taken on
the actual induced torus graph. -/
theorem checkerboardSevenSelectedFaces_preconnected (S : Finset V₇)
    (hS : ((torusGraph L L).induce (S : Set V₇)).Preconnected) :
    ((torusGraph L L).induce (checkerboardSevenSelectedFaces S : Set V₇)).Preconnected := by
  intro a b
  obtain ⟨u, hu, c, hc, hAc⟩ := selected_face_attaches a.prop
  obtain ⟨v, hv, d, hd, hBd⟩ := selected_face_attaches b.prop
  obtain ⟨p⟩ := hS ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨_, _, h⟩ := hAc.trans ((occupied_walk_anchors p c d hc hd).trans hBd.symm)
  exact h

/-- A square-growth step adds no site, a site with two distinct earlier
neighbors, or two adjacent sites each with an earlier neighbor. -/
inductive CheckerboardSevenAddedBlock (old : Finset V₇) : Finset V₇ → Prop
  | none : CheckerboardSevenAddedBlock old ∅
  | singleton (x : V₇) {a b : V₇} (ha : a ∈ old) (hb : b ∈ old) (hne : a ≠ b)
      (hxa : (torusGraph L L).Adj x a) (hxb : (torusGraph L L).Adj x b) :
      CheckerboardSevenAddedBlock old {x}
  | dimer (x y : V₇) (hxy : (torusGraph L L).Adj x y) {a b : V₇}
      (ha : a ∈ old) (hb : b ∈ old) (hxa : (torusGraph L L).Adj x a)
      (hyb : (torusGraph L L).Adj y b) : CheckerboardSevenAddedBlock old {x, y}

private theorem addedBlock_quad (old : Finset V₇) {a b x y : V₇}
    (ha : a ∈ old) (hb : b ∈ old) (hay : a ≠ y) (hbx : b ≠ x)
    (hax : (torusGraph L L).Adj a x) (hby : (torusGraph L L).Adj b y)
    (hxy : (torusGraph L L).Adj x y) :
    CheckerboardSevenAddedBlock old ({a, b, x, y} \ old) := by
  by_cases hx : x ∈ old <;> by_cases hy : y ∈ old
  · have h : ({a, b, x, y} : Finset V₇) \ old = ∅ := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
      grind
    rw [h]
    exact .none
  · have h : ({a, b, x, y} : Finset V₇) \ old = {y} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [h]
    exact .singleton y hb hx hbx hby.symm hxy.symm
  · have h : ({a, b, x, y} : Finset V₇) \ old = {x} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [h]
    exact .singleton x ha hy hay hax.symm hxy
  · have h : ({a, b, x, y} : Finset V₇) \ old = {x, y} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [h]
    exact .dimer x y hxy ha hb hax.symm hby.symm

omit [NeZero L] [Fact (1 < L)] in
private theorem faceSites_eq (v : V₇) :
    checkerboardSevenFaceSites v = {v, right v, up v, right (up v)} := rfl

private theorem ne_corner (v : V₇) : v ≠ right (up v) := by
  intro h
  have hFirst := congrArg Prod.fst h
  exact (adj_right v).ne (Prod.ext hFirst rfl)

private theorem right_ne_up (v : V₇) : right v ≠ up v := by
  intro h
  exact (adj_right v).ne (Prod.ext (congrArg Prod.fst h).symm rfl)

/-- Actual sites newly covered by a neighboring square have the local
geometry required by the singleton/dimer inverse-moment estimates. -/
theorem checkerboardSevenAdjacentFaces_addedBlock (old : Finset V₇) (u v : V₇)
    (hOld : checkerboardSevenFaceSites u ⊆ old) (h : (torusGraph L L).Adj u v) :
    CheckerboardSevenAddedBlock old (checkerboardSevenFaceSites v \ old) := by
  rw [TNLean.PEPS.torusGraph_adj, TNLean.PEPS.torusHorizontalNeighbor,
    TNLean.PEPS.torusVerticalNeighbor] at h
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have he : right u = v := Prod.ext hx hy
    have h₁ : v ∈ old := hOld (by rw [← he]; simp [faceSites_eq])
    have h₂ : up v ∈ old := hOld (by rw [← he]; simp [faceSites_eq, up, right])
    have hSites : checkerboardSevenFaceSites v = {v, up v, right v, right (up v)} := by
      rw [faceSites_eq, Finset.insert_comm (right v) (up v)]
    rw [hSites]
    exact addedBlock_quad old h₁ h₂ (ne_corner v) (right_ne_up v).symm
      (adj_right v) (adj_right (up v)) (adj_up (right v))
  · have he : right v = u := Prod.ext hx hy.symm
    have h₁ : right v ∈ old := hOld (by rw [he]; simp [faceSites_eq])
    have h₂ : right (up v) ∈ old :=
      hOld (by change up (right v) ∈ _; rw [he]; simp [faceSites_eq])
    have hSites : checkerboardSevenFaceSites v = {right v, right (up v), v, up v} := by
      ext z
      simp only [faceSites_eq, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hSites]
    exact addedBlock_quad old h₁ h₂ (right_ne_up v) (ne_corner v).symm
      (adj_right v).symm (adj_right (up v)).symm (adj_up v)
  · have he : up u = v := Prod.ext hx hy
    have h₁ : v ∈ old := hOld (by rw [← he]; simp [faceSites_eq])
    have h₂ : right v ∈ old := hOld (by rw [← he]; simp [faceSites_eq])
    rw [faceSites_eq]
    exact addedBlock_quad old h₁ h₂ (ne_corner v) (right_ne_up v)
      (adj_up v) (adj_up (right v)) (adj_right (up v))
  · have he : up v = u := Prod.ext hx.symm hy
    have h₁ : up v ∈ old := hOld (by rw [he]; simp [faceSites_eq])
    have h₂ : right (up v) ∈ old := hOld (by rw [he]; simp [faceSites_eq])
    have hSites : checkerboardSevenFaceSites v = {up v, right (up v), v, right v} := by
      ext z
      simp only [faceSites_eq, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hSites]
    exact addedBlock_quad old h₁ h₂ (right_ne_up v).symm (ne_corner v).symm
      (adj_up v).symm (adj_up (right v)).symm (adj_right v)

end PEPSProofs.ReadoutBorn
