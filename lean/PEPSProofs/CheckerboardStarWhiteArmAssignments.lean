import PEPSProofs.CheckerboardStarWhiteArmHistory

/-! Every retained-leg assignment on the arms of a white generation can
be made along a prefix of actual matrix deletions. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ArmDeletionHistory

variable {start c : Cut G} {arms done : Finset V} {inputs : V → Finset V}

/-- An original selected edge stays selected until its live endpoint is deleted. -/
theorem selected_edge_of_not_done (history : ArmDeletionHistory start arms inputs done c)
    {e : V × V} (he : e ∈ start.selected) (hNotDone : e.1 ∉ done) : e ∈ c.selected := by
  induction history with
  | initial => exact he
  | @deletion priorDone priorCut prior b hb hSelected hInputs ih =>
    have hPrior : e.1 ∉ priorDone := fun h ↦ hNotDone (Finset.mem_insert_of_mem h)
    have hne : e.1 ≠ b := fun h ↦ hNotDone (Finset.mem_insert.mpr (Or.inl h))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ih hPrior, hne⟩)

/-- An unprocessed arm can be chosen next with any of its original inputs. -/
theorem legal_next (history : ArmDeletionHistory start arms inputs done c) {b : V}
    (hSelected : b ∈ start.selected.image Prod.fst) (hNotDone : b ∉ done)
    (hNonadjacent : ∀ a ∈ arms, ¬G.Adj b a)
    (hInputs : inputs b ⊆ start.freshNeighbors b) :
    b ∈ c.selected.image Prod.fst ∧ inputs b ⊆ c.freshNeighbors b := by
  constructor
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hSelected
    exact Finset.mem_image_of_mem _ (history.selected_edge_of_not_done he hNotDone)
  · rwa [history.freshNeighbors_eq_of_not_adj b hNonadjacent]

/-- Every assignment on an exact subset of independent selected arms has an
actual matrix deletion history. -/
theorem exists_of_subset (hSelected : arms ⊆ start.selected.image Prod.fst)
    (hNonadjacent : ∀ b ∈ arms, ∀ a ∈ arms, ¬G.Adj b a)
    (hDone : done ⊆ arms) (hInputs : ∀ b ∈ done, inputs b ⊆ start.freshNeighbors b) :
    ∃ c : Cut G, ArmDeletionHistory start arms inputs done c := by
  induction done using Finset.induction_on with
  | empty => exact ⟨start, .initial⟩
  | insert b prior hbNotDone ih =>
    obtain ⟨c, history⟩ := ih ((Finset.subset_insert b prior).trans hDone)
      (fun a ha ↦ hInputs a (Finset.mem_insert_of_mem ha))
    have hbDone := Finset.mem_insert_self b prior
    have hb := hDone hbDone
    obtain ⟨hNextSelected, hNextInputs⟩ :=
      history.legal_next (hSelected hb) hbNotDone (hNonadjacent b hb) (hInputs b hbDone)
    exact ⟨c.eraseRoot b (inputs b) hNextInputs true, history.deletion b hb hNextSelected hNextInputs⟩

/-- Processing black arms removes exactly their original black selections. -/
theorem blackSelected_eq_filter (history : ArmDeletionHistory start arms inputs done c)
    (black : V → Bool) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (hArms : ∀ b ∈ arms, black b = true) :
    c.blackSelected black = (start.blackSelected black).filter (fun e ↦ e.1 ∉ done) := by
  have hSubset : c.blackSelected black ⊆ start.blackSelected black := by
    induction history with
    | initial => exact Finset.Subset.rfl
    | @deletion priorDone priorCut prior b hb hSelected hInputs ih =>
      intro e he
      obtain ⟨he, hBlack⟩ := mem_blackSelected.mp he
      change e ∈ (priorCut.selected.filter fun a ↦ a.1 ≠ b) ∪
        (inputs b).image (fun v ↦ (v, b)) at he
      rcases Finset.mem_union.mp he with hOld | hNew
      · exact ih (mem_blackSelected.mpr ⟨(Finset.mem_filter.mp hOld).1, hBlack⟩)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hNew
        have hAdj := (G.mem_neighborFinset b v).mp (Finset.mem_sdiff.mp (hInputs hv)).1
        exact (hColor hAdj.symm (hBlack.trans (hArms b hb).symm)).elim
  ext e
  rw [Finset.mem_filter]
  constructor
  · intro he
    refine ⟨hSubset he, ?_⟩
    have hLive := (c.valid e (mem_blackSelected.mp he).1).2.1
    rw [history.removed_eq] at hLive
    exact fun hDone ↦ hLive (Finset.mem_union_right _ hDone)
  · rintro ⟨he, hNotDone⟩
    obtain ⟨hEdge, hBlack⟩ := mem_blackSelected.mp he
    exact mem_blackSelected.mpr ⟨history.selected_edge_of_not_done hEdge hNotDone, hBlack⟩

end ArmDeletionHistory

/-- Every retained-leg assignment on a chosen subset of a white root's black
arms is realized by an actual matrix deletion history. -/
theorem whiteRoot_armHistory_exists (old : Cut G) (black : V → Bool)
    (hWhite : old.blackSelected black = ∅) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : black x = false) (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    (keep : Bool) {inputs : V → Finset V} {done : Finset V} (hDone : done ⊆ J)
    (hInputs : ∀ b ∈ done, inputs b ⊆ (old.eraseRoot x J hJ keep).freshNeighbors b) :
    ∃ c : Cut G, ArmDeletionHistory (old.eraseRoot x J hJ keep) J inputs done c := by
  have hEdge (b : V) (hb : b ∈ J) :
      (b, x) ∈ (old.eraseRoot x J hJ keep).blackSelected black := by
    rw [old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ keep]
    exact Finset.mem_image_of_mem _ hb
  refine ArmDeletionHistory.exists_of_subset ?_ ?_ hDone hInputs
  · intro b hb
    exact Finset.mem_image_of_mem Prod.fst (mem_blackSelected.mp (hEdge b hb)).1
  · intro b hb a ha hAdj
    exact hColor hAdj ((mem_blackSelected.mp (hEdge b hb)).2.trans
      (mem_blackSelected.mp (hEdge a ha)).2.symm)

/-- The black selection during a white generation consists of the unprocessed
arms, each with its original selected edge back to the white root. -/
theorem whiteRoot_armHistory_blackSelected (old : Cut G) (black : V → Bool)
    (hWhite : old.blackSelected black = ∅) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : black x = false) (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    (keep : Bool) {inputs : V → Finset V} {done : Finset V} {c : Cut G}
    (history : ArmDeletionHistory (old.eraseRoot x J hJ keep) J inputs done c) :
    c.blackSelected black = (J \ done).image (fun b ↦ (b, x)) := by
  have hStart := old.whiteRoot_eraseRoot_blackSelected black hWhite hColor x hx J hJ keep
  have hBlack (b : V) (hb : b ∈ J) : black b = true := by
    have he : (b, x) ∈ (old.eraseRoot x J hJ keep).blackSelected black := by
      rw [hStart]
      exact Finset.mem_image_of_mem _ hb
    exact (mem_blackSelected.mp he).2
  rw [history.blackSelected_eq_filter black hColor hBlack, hStart, Finset.filter_image]
  have hRemaining : (J.filter fun b ↦ b ∉ done) = J \ done := by
    ext b
    rw [Finset.mem_filter, Finset.mem_sdiff]
  rw [hRemaining]

/-- Completing the matrix continuation leaves an all-white frontier. -/
theorem whiteRoot_armHistory_complete_white (old : Cut G) (black : V → Bool)
    (hWhite : old.blackSelected black = ∅) (hColor : ∀ {u v}, G.Adj u v → black u ≠ black v)
    (x : V) (hx : black x = false) (J : Finset V) (hJ : J ⊆ old.freshNeighbors x)
    (keep : Bool) {inputs : V → Finset V} {c : Cut G}
    (history : ArmDeletionHistory (old.eraseRoot x J hJ keep) J inputs J c) :
    c.blackSelected black = ∅ := by
  rw [old.whiteRoot_armHistory_blackSelected black hWhite hColor x hx J hJ keep history,
    Finset.sdiff_self, Finset.image_empty]

end PEPSProofs.FrontierFive.Cut
