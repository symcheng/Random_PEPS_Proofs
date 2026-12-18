import PEPSProofs.CheckerboardStarStep
import PEPSProofs.CheckerboardStarWhiteArmHistory

/-! Identify the empty retained-input choice in the actual singleton
white generation. It is the exceptional prefix with no spectators. -/

namespace PEPSProofs.FrontierFive.Cut

variable {X : Type*} [Fintype X]
variable {G : SimpleGraph X} [DecidableRel G.Adj]

namespace ArmDeletionHistory

variable [DecidableEq X]
variable {start c : Cut G} {arms done : Finset X} {inputs : X → Finset X}

/-- The final selected edges are the original and newly retained edges
whose live endpoints have survived the arm prefix. -/
theorem mem_selected_iff (h : ArmDeletionHistory start arms inputs done c) (e : X × X) :
    e ∈ c.selected ↔ e.1 ∉ done ∧ (e ∈ start.selected ∨ e.2 ∈ done ∧ e.1 ∈ inputs e.2) := by
  induction h with
  | initial => simp
  | @deletion priorDone priorCut prior b hb hSelected hInputs ih =>
      change e ∈ priorCut.selected.filter (fun p => p.1 ≠ b) ∪
          (inputs b).image (fun v => (v, b)) ↔ _
      have hArrival : e ∈ (inputs b).image (fun v => (v, b)) ↔ e.2 = b ∧ e.1 ∈ inputs b := by
        rw [Finset.mem_image]
        exact ⟨fun ⟨v, hv, he⟩ => ⟨(congrArg Prod.snd he).symm, congrArg Prod.fst he ▸ hv⟩,
          fun ⟨he, hv⟩ => ⟨e.1, hv, Prod.ext rfl he.symm⟩⟩
      rw [Finset.mem_union, Finset.mem_filter, ih, hArrival]
      simp only [Finset.mem_insert, not_or]
      have hLive : e.1 ∈ inputs b → e.1 ≠ b ∧ e.1 ∉ priorDone := by
        intro he
        obtain ⟨hNear, hLive⟩ := Finset.mem_sdiff.mp (hInputs he)
        refine ⟨((G.mem_neighborFinset b e.1).mp hNear).ne', ?_⟩
        rw [prior.removed_eq] at hLive
        exact fun hDone => hLive (Finset.mem_union_right _ hDone)
      by_cases he : e.2 = b
      · simp only [he, true_or, true_and]
        tauto
      · simp only [he, false_and, or_false, false_or]
        tauto

/-- When all initially selected endpoints are black arms, the only way
there are no new selected endpoints at a prefix is that every processed
arm kept zero inputs. -/
theorem selectedEndpoints_eq_remaining_iff (h : ArmDeletionHistory start arms inputs done c)
    (hStart : start.selected.image Prod.fst = arms)
    (hIndependent : ∀ a ∈ arms, ∀ b ∈ arms, ¬ G.Adj a b) :
    c.selected.image Prod.fst = arms \ done ↔ ∀ a ∈ done, inputs a = ∅ := by
  have hOutside {a v : X} (ha : a ∈ done) (hv : v ∈ inputs a) : v ∉ arms :=
    fun hMem => hIndependent v hMem a (h.done_subset ha) (h.adj_of_mem_inputs ha hv)
  have hRemaining : arms \ done ⊆ c.selected.image Prod.fst := by
    intro v hv
    obtain ⟨hvArm, hvFresh⟩ := Finset.mem_sdiff.mp hv
    have hvOld : v ∈ start.selected.image Prod.fst := hStart.symm ▸ hvArm
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvOld
    exact Finset.mem_image_of_mem _ ((h.mem_selected_iff e).mpr ⟨hvFresh, Or.inl he⟩)
  constructor
  · intro he a ha
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvSel : (v, a) ∈ c.selected := (h.mem_selected_iff (v, a)).mpr
      ⟨fun hDone => hOutside ha hv (h.done_subset hDone), Or.inr ⟨ha, hv⟩⟩
    exact hOutside ha hv (Finset.mem_sdiff.mp (he ▸ Finset.mem_image_of_mem Prod.fst hvSel)).1
  · intro hEmpty
    refine Finset.Subset.antisymm ?_ hRemaining
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hFresh, hOld | ⟨ha, haInput⟩⟩ := (h.mem_selected_iff e).mp he
    · exact Finset.mem_sdiff.mpr ⟨hStart ▸ Finset.mem_image_of_mem Prod.fst hOld, hFresh⟩
    · rw [hEmpty e.2 ha] at haInput
      exact (Finset.notMem_empty _ haInput).elim

end ArmDeletionHistory

/-- At the last arm of a singleton white generation, there are no
spectators exactly when all previous arms kept zero inputs. -/
theorem whiteSingleton_armHistory_spectators_empty_iff [LinearOrder X] (old : Cut G) (x : X)
    (hOld : ReadoutBorn.CheckerboardStar.spectators old x = ∅)
    {J done : Finset X} (hJ : J ⊆ old.freshNeighbors x)
    {actual : Cut G} {inputs : X → Finset X}
    (history : ArmDeletionHistory (old.eraseRoot x J hJ true) J inputs done actual)
    (hIndependent : ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b)
    (b : X) (hLast : J \ done = {b}) :
    ReadoutBorn.CheckerboardStar.spectators actual b = ∅ ↔ ∀ a ∈ done, inputs a = ∅ := by
  have hFilter : old.selected.filter (fun j => j.1 ≠ x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hn⟩ := Finset.mem_filter.mp he
    have hMem : e.1 ∈ ReadoutBorn.CheckerboardStar.spectators old x :=
      Finset.mem_erase.mpr ⟨hn, Finset.mem_image_of_mem _ he⟩
    rw [hOld] at hMem
    exact Finset.notMem_empty _ hMem
  have hStart : (old.eraseRoot x J hJ true).selected.image Prod.fst = J := by
    change (old.selected.filter (fun j => j.1 ≠ x) ∪ J.image (fun v => (v, x))).image Prod.fst = J
    simp [hFilter, Finset.image_image, Function.comp_def]
  rw [← history.selectedEndpoints_eq_remaining_iff hStart hIndependent, hLast]
  change (actual.selected.image Prod.fst).erase b = ∅ ↔ actual.selected.image Prod.fst = {b}
  rw [Finset.erase_eq_empty_iff]
  suffices hSelected : (b, x) ∈ actual.selected by
    have hMem : b ∈ actual.selected.image Prod.fst := Finset.mem_image_of_mem _ hSelected
    refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
    intro he
    rw [he] at hMem
    exact Finset.notMem_empty _ hMem
  have hRemain : b ∈ J \ done := hLast.symm ▸ Finset.mem_singleton_self b
  obtain ⟨hb, hbFresh⟩ := Finset.mem_sdiff.mp hRemain
  apply (history.mem_selected_iff (b, x)).mpr
  refine ⟨hbFresh, Or.inl ?_⟩
  change (b, x) ∈ old.selected.filter (fun j => j.1 ≠ x) ∪ J.image (fun v => (v, x))
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)

end PEPSProofs.FrontierFive.Cut
