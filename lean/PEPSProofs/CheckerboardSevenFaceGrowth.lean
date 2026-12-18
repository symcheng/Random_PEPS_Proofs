import PEPSProofs.CheckerboardSevenFaceConnectivity

/-! Start from a chosen selected square and add the remaining squares
through shared sides. This order uses only occupied support geometry. -/

namespace PEPSProofs.ReadoutBorn

open TNLean.PEPS (TorusVertex torusGraph)

private theorem walk_crosses {A : Type*} {G : SimpleGraph A} {u v : A}
    (p : G.Walk u v) (inside : A → Prop) :
    inside u → ¬ inside v → ∃ x y, inside x ∧ ¬ inside y ∧ G.Adj x y := by
  classical
  induction p with
  | nil => exact fun h hn ↦ (hn h).elim
  | @cons a b c hab _ ih =>
    intro ha hc
    by_cases hb : inside b
    · exact ih hb hc
    · exact ⟨a, b, ha, hb, hab⟩

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

local notation "V₇" => TorusVertex L L

/-- An order of selected squares attached to a chosen seed square.
Each new anchor is adjacent to an earlier anchor. -/
inductive CheckerboardSevenFaceGrowth (S : Finset V₇) (seed : V₇) : Finset V₇ → Prop
  | start (hs : seed ∈ checkerboardSevenSelectedFaces S) :
      CheckerboardSevenFaceGrowth S seed {seed}
  | add {old : Finset V₇} {a b : V₇} (h : CheckerboardSevenFaceGrowth S seed old)
      (ha : a ∈ old) (hb : b ∈ checkerboardSevenSelectedFaces S) (hbNew : b ∉ old)
      (hab : (torusGraph L L).Adj a b) : CheckerboardSevenFaceGrowth S seed (insert b old)

/-- Any selected seed can be used to grow all the squares of a connected
support. The first edge of a path leaving the current set supplies the
next square. -/
theorem checkerboardSevenFaceGrowth_from_seed (S : Finset V₇) (seed : V₇)
    (hs : seed ∈ checkerboardSevenSelectedFaces S)
    (hS : ((torusGraph L L).induce (S : Set V₇)).Preconnected) :
    CheckerboardSevenFaceGrowth S seed (checkerboardSevenSelectedFaces S) := by
  classical
  let F := checkerboardSevenSelectedFaces S
  have hF := checkerboardSevenSelectedFaces_preconnected S hS
  have extend (old : Finset V₇) (ho : old ⊆ F) (hseed : seed ∈ old)
      (hOld : CheckerboardSevenFaceGrowth S seed old) : CheckerboardSevenFaceGrowth S seed F := by
    induction hn : (F \ old).card using Nat.strong_induction_on generalizing old with
    | h n ih =>
      by_cases hAll : F ⊆ old
      · rwa [Finset.Subset.antisymm ho hAll] at hOld
      · obtain ⟨target, htF, htOld⟩ := Finset.not_subset.mp hAll
        obtain ⟨p⟩ := hF ⟨seed, hs⟩ ⟨target, htF⟩
        obtain ⟨a, b, ha, hb, hab⟩ :=
          walk_crosses p (fun x : (F : Set V₇) ↦ x.val ∈ old) hseed htOld
        have hNew : CheckerboardSevenFaceGrowth S seed (insert b.val old) :=
          hOld.add ha b.prop hb hab
        have hMissing : F \ insert b.val old = (F \ old).erase b.val := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
          tauto
        have hlt : (F \ insert b.val old).card < n := by
          rw [hMissing, ← hn]
          exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨b.prop, hb⟩)
        exact ih _ hlt (insert b.val old) (Finset.insert_subset b.prop ho)
          (Finset.mem_insert_of_mem hseed) hNew rfl
  exact extend {seed} (Finset.singleton_subset_iff.mpr hs) (Finset.mem_singleton_self seed) (.start hs)

/-- A seed block followed by disjoint singleton or dimer additions.
An empty addition skips an already covered square. -/
inductive CheckerboardSevenBlockGrowth (seed : Finset V₇) : Finset V₇ → Prop
  | start : CheckerboardSevenBlockGrowth seed seed
  | add {old fresh : Finset V₇} (h : CheckerboardSevenBlockGrowth seed old)
      (hDisjoint : Disjoint old fresh) (hBlock : CheckerboardSevenAddedBlock old fresh) :
      CheckerboardSevenBlockGrowth seed (old ∪ fresh)

private theorem blockGrowth_of_faces {S : Finset V₇} {seed : V₇} {faces : Finset V₇}
    (h : CheckerboardSevenFaceGrowth S seed faces) :
    CheckerboardSevenBlockGrowth (checkerboardSevenFaceSites seed)
      (faces.biUnion checkerboardSevenFaceSites) := by
  induction h with
  | start _ =>
    simpa using (show CheckerboardSevenBlockGrowth (checkerboardSevenFaceSites seed)
      (checkerboardSevenFaceSites seed) from .start)
  | @add previous a b _ ha _ _ hab ih =>
    let H := previous.biUnion checkerboardSevenFaceSites
    have hOld : checkerboardSevenFaceSites a ⊆ H :=
      fun _ hx ↦ Finset.mem_biUnion.mpr ⟨a, ha, hx⟩
    have hBlock := checkerboardSevenAdjacentFaces_addedBlock H a b hOld hab
    have hDisjoint : Disjoint H (checkerboardSevenFaceSites b \ H) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 h₁
    have hUnion : (insert b previous).biUnion checkerboardSevenFaceSites =
        H ∪ (checkerboardSevenFaceSites b \ H) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, H]
      constructor
      · rintro ⟨f, rfl | hf, hx⟩
        · by_cases hxH : ∃ y ∈ previous, x ∈ checkerboardSevenFaceSites y
          · exact Or.inl hxH
          · exact Or.inr ⟨hx, hxH⟩
        · exact Or.inl ⟨f, hf, hx⟩
      · rintro (⟨f, hf, hx⟩ | ⟨hx, _⟩)
        · exact ⟨f, Or.inr hf, hx⟩
        · exact ⟨b, Or.inl rfl, hx⟩
    rw [hUnion]
    exact .add ih hDisjoint hBlock

private theorem connected_support_has_neighbor {S : Finset V₇}
    (hS : ((torusGraph L L).induce (S : Set V₇)).Preconnected) (hLarge : 1 < S.card) :
    ∀ x ∈ S, ∃ y ∈ S, (torusGraph L L).Adj x y := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hLarge
  let : Nontrivial (S : Set V₇) :=
    ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
  intro x hx
  obtain ⟨y, hxy⟩ := hS.exists_adj_of_nontrivial ⟨x, hx⟩
  exact ⟨y.val, y.prop, hxy⟩

/-- The actual selected-square halo admits the manuscript's geometric
block order. After the chosen seed, a singleton meets two earlier
neighbors, and each endpoint of a dimer meets an earlier neighbor
outside the dimer. -/
theorem checkerboardSevenBlockGrowth_from_seed (S : Finset V₇) (seed : V₇)
    (hs : seed ∈ checkerboardSevenSelectedFaces S)
    (hS : ((torusGraph L L).induce (S : Set V₇)).Preconnected) (hLarge : 1 < S.card) :
    CheckerboardSevenBlockGrowth (checkerboardSevenFaceSites seed) (checkerboardSevenFaceHalo S) := by
  rw [checkerboardSevenFaceHalo_eq_union S (connected_support_has_neighbor hS hLarge)]
  exact blockGrowth_of_faces (checkerboardSevenFaceGrowth_from_seed S seed hs hS)

/-- Choose the seed square to touch any specified occupied vertex, such
as a site guaranteed to be traced in the cavity comparison. -/
theorem checkerboardSevenBlockGrowth_at_vertex (S : Finset V₇) (x : V₇) (hx : x ∈ S)
    (hS : ((torusGraph L L).induce (S : Set V₇)).Preconnected) (hLarge : 1 < S.card) :
    ∃ seed ∈ checkerboardSevenSelectedFaces S, x ∈ checkerboardSevenFaceSites seed ∧
      CheckerboardSevenBlockGrowth (checkerboardSevenFaceSites seed) (checkerboardSevenFaceHalo S) := by
  obtain ⟨y, hy, hxy⟩ := connected_support_has_neighbor hS hLarge x hx
  obtain ⟨seed, hs, hxs, _⟩ := checkerboardSevenOccupiedEdge_has_face S hx hy hxy
  exact ⟨seed, hs, hxs, checkerboardSevenBlockGrowth_from_seed S seed hs hS hLarge⟩

end PEPSProofs.ReadoutBorn
