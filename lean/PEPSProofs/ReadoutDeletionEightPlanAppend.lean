import PEPSProofs.ReadoutDeletionEightPlanEdges

/-! Concatenating checked growth sequences preserves the predecessor
coverage and adds their startup counts. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem ReadoutEightCoreOrder.exists_append {R A B : Finset V}
    (first : ReadoutEightCoreOrder G R A) (hFirst : first.allPredecessors)
    (next : ReadoutEightCoreOrder G (R ∪ A) B) (hNext : next.allPredecessors) (hAB : Disjoint A B) :
    ∃ plan : ReadoutEightCoreOrder G R (A ∪ B), plan.allPredecessors ∧
      plan.tally = first.tally.add next.tally := by
  induction first with
  | done R =>
    revert hNext next
    rw [Finset.union_empty, Finset.empty_union]
    intro next hn
    refine ⟨next, hn, ?_⟩
    simp only [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, Nat.zero_add]
  | @step R A C block hAC tail ih =>
    have hA : Disjoint A B := hAB.mono_left Finset.subset_union_left
    have hC : Disjoint C B := hAB.mono_left Finset.subset_union_right
    revert next
    rw [← Finset.union_assoc R A C]
    intro next hNext
    obtain ⟨later, hLater, hTally⟩ := ih hFirst.2 next hNext hC
    rw [Finset.union_assoc]
    refine ⟨.step block (Finset.disjoint_union_right.mpr ⟨hAC, hA⟩) later,
      ⟨hFirst.1, hLater⟩, ?_⟩
    simp only [ReadoutEightCoreOrder.tally, hTally, ReadoutEightCoreTally.add, Nat.add_assoc]

end PEPSProofs.ReadoutBorn
