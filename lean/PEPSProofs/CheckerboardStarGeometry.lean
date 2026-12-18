import PEPSProofs.FrontierInduction

/-! Geometric invariants of the black-priority star calculation. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A selected edge is colored by its remaining endpoint. -/
def blackSelected (c : Cut G) (black : V → Bool) : Finset (V × V) :=
  c.selected.filter (fun e ↦ black e.1 = true)

/-- The black part of the frontier is one group of at most three spokes. -/
def BlackStar (c : Cut G) (black : V → Bool) : Prop :=
  (c.blackSelected black).card ≤ 3 ∧
    ∀ e ∈ c.blackSelected black, ∀ f ∈ c.blackSelected black, e.2 = f.2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_blackSelected {c : Cut G} {black : V → Bool} {e : V × V} :
    e ∈ c.blackSelected black ↔ e ∈ c.selected ∧ black e.1 = true :=
  Finset.mem_filter

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem blackStar_of_blackSelected_empty (c : Cut G) (black : V → Bool)
    (h : c.blackSelected black = ∅) : c.BlackStar black := by
  simp [BlackStar, h]

omit [Fintype V] [DecidableRel G.Adj] in
theorem blackStar_selectedAt_singleton (c : Cut G) (black : V → Bool)
    (hc : c.BlackStar black) {v y : V} (h : (v, y) ∈ c.blackSelected black) :
    c.selectedAt v = {y} := by
  have hv := mem_blackSelected.mp h
  ext x
  rw [mem_selectedAt, Finset.mem_singleton]
  constructor
  · intro hx
    exact hc.2 (v, x) (mem_blackSelected.mpr ⟨hx, hv.2⟩) (v, y) h
  · rintro rfl
    exact hv.1

/-- Either child in the deletion rule preserves the same-parent property.
When a white endpoint is deleted, every newly selected black edge has
that endpoint as its parent. When a black endpoint is deleted, the
remaining black edges form a subset of the old group. -/
theorem blackStar_eraseRoot (c : Cut G) (black : V → Bool) (hc : c.BlackStar black)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : 0 < (c.selectedAt x).card) (hDegree : G.degree x ≤ 4)
    (hPriority : ∀ e ∈ c.blackSelected black, black x = true)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) (keepSpectators : Bool) :
    (c.eraseRoot x J hJ keepSpectators).BlackStar black := by
  by_cases hxBlack : black x = true
  · have hSub : (c.eraseRoot x J hJ keepSpectators).blackSelected black ⊆
        c.blackSelected black := by
      intro e he
      obtain ⟨he, heBlack⟩ := mem_blackSelected.mp he
      change e ∈ (if keepSpectators then c.selected.filter (fun a ↦ a.1 ≠ x) else ∅) ∪
        J.image (fun v ↦ (v, x)) at he
      rcases Finset.mem_union.mp he with he | he
      · cases keepSpectators
        · simp at he
        · exact mem_blackSelected.mpr ⟨(Finset.mem_filter.mp he).1, heBlack⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
        have ha := (G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp (hJ hv)).1
        exact (hColor ha.symm (heBlack.trans hxBlack.symm)).elim
    exact ⟨(Finset.card_le_card hSub).trans hc.1, fun e he f hf ↦ hc.2 e (hSub he) f (hSub hf)⟩
  · have hSub : (c.eraseRoot x J hJ keepSpectators).blackSelected black ⊆
        J.image (fun v ↦ (v, x)) := by
      intro e he
      obtain ⟨he, heBlack⟩ := mem_blackSelected.mp he
      change e ∈ (if keepSpectators then c.selected.filter (fun a ↦ a.1 ≠ x) else ∅) ∪
        J.image (fun v ↦ (v, x)) at he
      rcases Finset.mem_union.mp he with he | he
      · cases keepSpectators
        · simp at he
        · exact (hxBlack (hPriority e (mem_blackSelected.mpr
            ⟨(Finset.mem_filter.mp he).1, heBlack⟩))).elim
      · exact he
    have hSum := c.profile_fresh_sum x
    change (c.selectedAt x).card + _ + _ = _ at hSum
    have hCard : (c.freshNeighbors x).card ≤ 3 := by omega
    refine ⟨(Finset.card_le_card hSub).trans
      ((Finset.card_image_le).trans ((Finset.card_le_card hJ).trans hCard)), ?_⟩
    intro e he f hf
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hSub he)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hSub hf)
    rfl

/-- An isolated star has the center as its only deleted vertex. -/
def isolatedStar (x : V) (J : Finset V) (hJ : J ⊆ G.neighborFinset x) : Cut G where
  removed := {x}
  selected := J.image (fun v ↦ (v, x))
  valid := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    have h : G.Adj v x := ((G.mem_neighborFinset x v).mp (hJ hv)).symm
    exact ⟨h, by simpa only [Finset.mem_singleton] using h.ne, Finset.mem_singleton_self x⟩

theorem isolatedStar_blackStar (black : V → Bool) (x : V) (J : Finset V)
    (hJ : J ⊆ G.neighborFinset x) (hCard : J.card ≤ 3) :
    (isolatedStar x J hJ).BlackStar black := by
  have hSub : (isolatedStar x J hJ).blackSelected black ⊆ J.image (fun v ↦ (v, x)) :=
    fun _ he ↦ (mem_blackSelected.mp he).1
  refine ⟨(Finset.card_le_card hSub).trans (Finset.card_image_le.trans hCard), ?_⟩
  intro e he f hf
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hSub he)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hSub hf)
  rfl

/-- A readout at a black hole has only white selected neighbors. -/
theorem isolatedStar_blackSelected_empty (black : V → Bool)
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : black x = true) (J : Finset V) (hJ : J ⊆ G.neighborFinset x) :
    (isolatedStar x J hJ).blackSelected black = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he, heBlack⟩ := mem_blackSelected.mp he
  have hAdj := ((isolatedStar x J hJ).valid e he).1
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
  exact hColor hAdj (heBlack.trans hx.symm)

/-- A path of length at most two, using the square graph's actual edges. -/
def starNear (G : SimpleGraph V) (v y : V) : Prop :=
  v = y ∨ G.Adj v y ∨ ∃ w, G.Adj v w ∧ G.Adj w y

/-- Keep just the old deletions within two steps of the selected
frontier. Every specified parent leg remains present. -/
noncomputable def trimForStar (c : Cut G) : Cut G := by
  classical
  exact {
    removed := c.removed.filter (fun y ↦ ∃ e ∈ c.selected, starNear G e.1 y)
    selected := c.selected
    valid := fun e he ↦ by
      have hv := c.valid e he
      exact ⟨hv.1, fun hm ↦ hv.2.1 (Finset.mem_filter.mp hm).1,
        Finset.mem_filter.mpr ⟨hv.2.2, e, he, Or.inr (Or.inl hv.1)⟩⟩ }

/-- At a current frontier endpoint, or at a site reached by its next
deletion, trimming preserves all incident traces. -/
theorem cutNeighbors_trimForStar (c : Cut G) {e : V × V} (he : e ∈ c.selected) (v : V)
    (hNear : v = e.1 ∨ G.Adj v e.1) :
    c.trimForStar.cutNeighbors v = c.cutNeighbors v := by
  classical
  ext y
  simp only [trimForStar, cutNeighbors, Finset.mem_inter, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨hy, hDel⟩
  have ha := (G.mem_neighborFinset v y).mp hy
  refine ⟨hy, hDel, e, he, ?_⟩
  rcases hNear with rfl | hAdj
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr ⟨v, hAdj.symm, ha⟩)

theorem profile_trimForStar (c : Cut G) {e : V × V} (he : e ∈ c.selected) (v : V)
    (hNear : v = e.1 ∨ G.Adj v e.1) :
    c.trimForStar.profile v = c.profile v := by
  have hSel : c.trimForStar.selectedAt v = c.selectedAt v := rfl
  simp only [profile, hSel, c.cutNeighbors_trimForStar he v hNear]

/-- The set of legal children of a deletion is unchanged by the
two-neighborhood trim. -/
theorem freshNeighbors_trimForStar (c : Cut G) {x y : V} (hxy : (x, y) ∈ c.selected) :
    c.trimForStar.freshNeighbors x = c.freshNeighbors x := by
  classical
  have hc := c.cutNeighbors_trimForStar hxy x (Or.inl rfl)
  ext z
  simp only [freshNeighbors, Finset.mem_sdiff]
  by_cases hz : z ∈ G.neighborFinset x
  · have hDel : z ∈ c.trimForStar.removed ↔ z ∈ c.removed := by
      have h := Finset.ext_iff.mp hc z
      simpa only [cutNeighbors, Finset.mem_inter, hz, true_and] using h
    simp only [hz, true_and, hDel]
  · simp only [hz, false_and]

/-- The matched surviving frontier after a deletion has the same leg
profiles with or without the two-neighborhood trim. -/
theorem profile_eraseRoot_trimForStar (c : Cut G) {x y : V} (hxy : (x, y) ∈ c.selected)
    (J : Finset V) (hJ : J ⊆ c.freshNeighbors x) (hJ' : J ⊆ c.trimForStar.freshNeighbors x)
    (keep : Bool) {f : V × V} (hf : f ∈ (c.eraseRoot x J hJ keep).selected) :
    (c.trimForStar.eraseRoot x J hJ' keep).profile f.1 = (c.eraseRoot x J hJ keep).profile f.1 := by
  classical
  have hNear : ∃ e ∈ c.selected, f.1 = e.1 ∨ G.Adj f.1 e.1 := by
    change f ∈ (if keep then c.selected.filter (fun e ↦ e.1 ≠ x) else ∅) ∪
      J.image (fun v ↦ (v, x)) at hf
    rcases Finset.mem_union.mp hf with hf | hf
    · cases keep
      · simp at hf
      · exact ⟨f, (Finset.mem_filter.mp hf).1, Or.inl rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hf
      exact ⟨(x, y), hxy, Or.inr
        ((G.mem_neighborFinset x v).mp (Finset.mem_sdiff.mp (hJ hv)).1).symm⟩
  obtain ⟨e, he, hNear⟩ := hNear
  have hOld := c.cutNeighbors_trimForStar he f.1 hNear
  have hSel : (c.trimForStar.eraseRoot x J hJ' keep).selectedAt f.1 =
      (c.eraseRoot x J hJ keep).selectedAt f.1 := rfl
  have hGrow : (c.trimForStar.eraseRoot x J hJ' keep).cutNeighbors f.1 =
      (c.eraseRoot x J hJ keep).cutNeighbors f.1 := by
    ext v
    simp only [eraseRoot, cutNeighbors, Finset.mem_inter, Finset.mem_insert]
    by_cases hv : v ∈ G.neighborFinset f.1
    · have hDel : v ∈ c.trimForStar.removed ↔ v ∈ c.removed := by
        have h := Finset.ext_iff.mp hOld v
        simpa only [cutNeighbors, Finset.mem_inter, hv, true_and] using h
      simp only [hDel]
    · simp only [hv, false_and]
  simp only [profile, hGrow, hSel]

end PEPSProofs.FrontierFive.Cut
