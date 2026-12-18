import PEPSProofs.CheckerboardStarGeometry

/-! The black arms in a white generation are exactly the retained
fresh neighbors of the first, white deletion. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem fresh_black_of_white_root (c : Cut G) (black : V → Bool) {x y : V}
    (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (hx : black x = false) (hy : y ∈ c.freshNeighbors x) : black y = true := by
  have hAdj := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hy).1
  cases h : black y
  · exact False.elim (hColor hAdj (hx.trans h.symm))
  · rfl

/-- The first child of an all-white frontier has a black selection
indexed by exactly its retained fresh legs. -/
theorem whiteRoot_eraseRoot_blackSelected (c : Cut G) (black : V → Bool)
    (hWhite : c.blackSelected black = ∅) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : black x = false) (J : Finset V) (hJ : J ⊆ c.freshNeighbors x)
    (keep : Bool) :
    (c.eraseRoot x J hJ keep).blackSelected black = J.image (fun y ↦ (y, x)) := by
  ext e
  rw [mem_blackSelected]
  change (e ∈ (if keep then c.selected.filter (fun a ↦ a.1 ≠ x) else ∅) ∪
      J.image (fun y ↦ (y, x)) ∧ black e.1 = true) ↔ e ∈ J.image (fun y ↦ (y, x))
  constructor
  · rintro ⟨he, hBlack⟩
    rcases Finset.mem_union.mp he with hOld | hNew
    · cases keep
      · simp at hOld
      · have h : e ∈ c.blackSelected black :=
          mem_blackSelected.mpr ⟨(Finset.mem_filter.mp hOld).1, hBlack⟩
        simp [hWhite] at h
    · exact hNew
  · intro he
    refine ⟨Finset.mem_union_right _ he, ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    exact fresh_black_of_white_root c black hColor hx (hJ hy)

/-- A black arm has one selected leg to the white root and keeps the
other traced legs it had before that deletion, in either child branch. -/
theorem whiteRoot_eraseRoot_arm_profile (c : Cut G) (black : V → Bool)
    (hWhite : c.blackSelected black = ∅) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : black x = false) (hLive : x ∉ c.removed) (J : Finset V)
    (hJ : J ⊆ c.freshNeighbors x) (keep : Bool) {y : V} (hy : y ∈ J) :
    (c.eraseRoot x J hJ keep).profile y = (1, (c.profile y).2) := by
  have hBlack := fresh_black_of_white_root c black hColor hx (hJ hy)
  have hEmpty : c.selectedAt y = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
    have h : (y, z) ∈ c.blackSelected black := mem_blackSelected.mpr ⟨mem_selectedAt.mp hz, hBlack⟩
    simp [hWhite] at h
  have hZero : (c.profile y).1 = 0 := by simp only [profile, hEmpty, Finset.card_empty]
  cases keep
  · rw [c.profile_eraseRoot_scalar_selected x J hJ hLive hy, hZero, zero_add]
  · rw [c.profile_eraseRoot_matrix_in_fresh x J hJ hLive (hJ hy), ite_eq_left hy, hZero, zero_add]

end PEPSProofs.FrontierFive.Cut
