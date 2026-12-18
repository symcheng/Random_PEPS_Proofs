import PEPSProofs.AmplitudeFinitePowersCorrection

/-! The patch variables of disjoint, nonadjacent regions split into two separate lists. -/

noncomputable section

namespace PEPSProofs.AmplitudeFinitePowers

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B U : Finset V}

theorem mem_componentPatch {C : (G.induce (A : Set V)).ConnectedComponent} {x : V} :
    x ∈ componentPatch G A C ↔ ∃ hx : x ∈ A,
      (G.induce (A : Set V)).connectedComponentMk ⟨x, hx⟩ = C := by
  classical
  simp only [componentPatch, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨v, hv⟩, h, e⟩ ↦ e ▸ ⟨hv, h⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩

theorem componentPatch_connected (C : (G.induce (A : Set V)).ConnectedComponent) :
    (G.induce (componentPatch G A C : Set V)).Connected := by
  let f : C.toSimpleGraph →g G.induce (componentPatch G A C : Set V) :=
    ⟨fun v ↦ ⟨v.val.val, mem_componentPatch.mpr ⟨v.val.property, v.property⟩⟩,
      fun {_ _} e ↦ e⟩
  apply C.connected_toSimpleGraph.map f
  rintro ⟨x, hx⟩
  obtain ⟨hxA, h⟩ := mem_componentPatch.mp hx
  exact ⟨⟨⟨x, hxA⟩, h⟩, rfl⟩

def ClosedIn (G : SimpleGraph V) (A U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ A, G.Adj x y → y ∈ U

theorem connected_subset_closed (hc : (G.induce (B : Set V)).Connected)
    (hB : B ⊆ A) (hU : ClosedIn G A U) {x : V} (hx : x ∈ B) (hxU : x ∈ U) : B ⊆ U := by
  have stay {a b : B} (p : (G.induce (B : Set V)).Walk a b) :
      a.val ∈ U → b.val ∈ U := by
    induction p with
    | nil => exact id
    | @cons u v w h _ ih => exact fun hu ↦ ih (hU _ hu _ (hB v.property) h)
  intro y hy
  obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact stay p hxU

theorem componentPatch_closed (C : (G.induce (A : Set V)).ConnectedComponent) :
    ClosedIn G A (componentPatch G A C) := by
  intro x hx y hy hxy
  obtain ⟨hxA, he⟩ := mem_componentPatch.mp hx
  have ha : (G.induce (A : Set V)).Adj ⟨x, hxA⟩ ⟨y, hy⟩ := hxy
  exact mem_componentPatch.mpr ⟨hy, (ConnectedComponent.sound ha.symm.reachable).trans he⟩

theorem componentPatch_subset (C : (G.induce (A : Set V)).ConnectedComponent) :
    componentPatch G A C ⊆ A := by
  exact fun _ hx ↦ (mem_componentPatch.mp hx).choose

theorem componentPatch_injective (G : SimpleGraph V) (A : Finset V) :
    Function.Injective (componentPatch G A) := by
  intro C D he
  obtain ⟨x, hx⟩ := C.exists_rep
  have hd : x.val ∈ componentPatch G A D := he ▸ mem_componentPatch.mpr ⟨x.property, hx⟩
  exact hx.symm.trans (mem_componentPatch.mp hd).choose_spec

def patches (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) := by
  classical
  let : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
  exact Finset.univ.image (componentPatch G A)

theorem mem_patches : U ∈ patches G A ↔
    U ⊆ A ∧ (G.induce (U : Set V)).Connected ∧ ClosedIn G A U := by
  classical
  let : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
  constructor
  · intro h
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨componentPatch_subset C, componentPatch_connected C, componentPatch_closed C⟩
  · rintro ⟨hs, hc, hcl⟩
    obtain ⟨x, hx⟩ := hc.nonempty
    let C := (G.induce (A : Set V)).connectedComponentMk ⟨x, hs hx⟩
    have hp : x ∈ componentPatch G A C := mem_componentPatch.mpr ⟨hs hx, rfl⟩
    exact Finset.mem_image.mpr ⟨C, Finset.mem_univ _, Finset.Subset.antisymm
      (connected_subset_closed (componentPatch_connected C) (componentPatch_subset C) hcl hp hx)
      (connected_subset_closed hc hs (componentPatch_closed C) hx hp)⟩

variable [DecidableEq V]

def NoCross (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y

omit [DecidableEq V] in
theorem NoCross.symm (h : NoCross G A B) : NoCross G B A := by
  exact fun _ hx _ hy e ↦ h _ hy _ hx e.symm

theorem NoCross.closed (h : NoCross G A B) : ClosedIn G (A ∪ B) A := by
  intro x hx y hy e
  exact (Finset.mem_union.mp hy).resolve_right fun hy' ↦ h x hx y hy' e

theorem NoCross.split (h : NoCross G A B) (hs : U ⊆ A ∪ B)
    (hc : (G.induce (U : Set V)).Connected) : U ⊆ A ∨ U ⊆ B := by
  obtain ⟨x, hx⟩ := hc.nonempty
  rcases Finset.mem_union.mp (hs hx) with ha | hb
  · exact Or.inl (connected_subset_closed hc hs h.closed hx ha)
  · rw [Finset.union_comm] at hs
    exact Or.inr (connected_subset_closed hc hs h.symm.closed hx hb)

theorem NoCross.patches_left (h : NoCross G A B) :
    patches G A ⊆ patches G (A ∪ B) := by
  intro U hu
  obtain ⟨hs, hc, ht⟩ := mem_patches.mp hu
  exact mem_patches.mpr ⟨hs.trans Finset.subset_union_left, hc,
    fun x hx y hy e ↦ ht x hx y (h.closed x (hs hx) y hy e) e⟩

theorem NoCross.patches_union (h : NoCross G A B) :
    patches G (A ∪ B) = patches G A ∪ patches G B := by
  apply Finset.Subset.antisymm _ (Finset.union_subset h.patches_left
    (Finset.union_comm B A ▸ h.symm.patches_left))
  intro U hu
  obtain ⟨hs, hc, ht⟩ := mem_patches.mp hu
  rcases h.split hs hc with ha | hb
  · exact Finset.mem_union_left _ (mem_patches.mpr ⟨ha, hc,
      fun x hx y hy ↦ ht x hx y (Finset.mem_union_left _ hy)⟩)
  · exact Finset.mem_union_right _ (mem_patches.mpr ⟨hb, hc,
      fun x hx y hy ↦ ht x hx y (Finset.mem_union_right _ hy)⟩)

omit [DecidableEq V] in
theorem patches_disjoint (hd : Disjoint A B) : Disjoint (patches G A) (patches G B) := by
  refine Finset.disjoint_left.mpr fun U ha hb ↦ ?_
  obtain ⟨hs, hc, _⟩ := mem_patches.mp ha
  obtain ⟨x, hx⟩ := hc.nonempty
  exact Finset.disjoint_left.mp hd (hs hx) ((mem_patches.mp hb).1 hx)

theorem connected_of_no_split (hne : U.Nonempty)
    (h : ∀ A B, U = A ∪ B → Disjoint A B → NoCross G A B → U ⊆ A ∨ U ⊆ B) :
    (G.induce (U : Set V)).Connected := by
  rw [connected_iff]
  obtain ⟨z, hz⟩ := hne
  refine ⟨fun x y ↦ ?_, ⟨⟨z, hz⟩⟩⟩
  let C := (G.induce (U : Set V)).connectedComponentMk x
  let A := componentPatch G U C
  have hx : x.val ∈ A := mem_componentPatch.mpr ⟨x.property, rfl⟩
  have hs : A ⊆ U := componentPatch_subset C
  have he : U = A ∪ (U \ A) := (Finset.union_sdiff_of_subset hs).symm
  have hc : NoCross G A (U \ A) := fun u hu v hv e ↦
    (Finset.mem_sdiff.mp hv).2 (componentPatch_closed C _ hu _ (Finset.mem_sdiff.mp hv).1 e)
  rcases h A _ he Finset.disjoint_sdiff hc with ha | hb
  · exact ConnectedComponent.exact (mem_componentPatch.mp (ha y.property)).choose_spec.symm
  · exact ((Finset.mem_sdiff.mp (hb x.property)).2 hx).elim

end PEPSProofs.AmplitudeFinitePowers
