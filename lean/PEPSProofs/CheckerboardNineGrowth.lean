import PEPSProofs.ReadoutDeletionEightPlanTorusCore

/-! After the common square both denominators have a single order of ordinary blocks. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

theorem after_square (S : Finset TV) (hConn : ((Γ).induce (S : Set TV)).Connected)
    (P : ReadoutEightPlaquette Γ) (ha : P.a ∈ S) (hb : P.b ∈ S) :
    let W := closedSupportNeighborhood Γ S
    ∃ (T : Finset TV) (order : ReadoutEightCoreOrder Γ P.sites T),
      S ⊆ P.sites ∪ T ∧ P.sites ∪ T ⊆ W ∧ Disjoint P.sites T ∧
      order.allPredecessors ∧ order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 ∧
      ∀ u ∈ W \ (P.sites ∪ T), readoutEightEarlierDegree Γ W u = 1 := by
  intro W
  obtain ⟨A, early, hS, hW, hd, he, h₁, h₂⟩ := readoutEight_torus_after_square S hConn P ha hb
  obtain ⟨B, late, hB, hl, h₃, h₄, ht⟩ :=
    readoutEight_complete_core S (P.sites ∪ A) hS (fun v ↦ (torus_degree_four v).le)
  have hdis : Disjoint (P.sites ∪ A) B :=
    Finset.disjoint_left.mpr fun _ hu hv ↦ (Finset.mem_sdiff.mp (hB hv)).2 hu
  obtain ⟨order, hall, hadd⟩ :=
    early.exists_append he late hl (hdis.mono_left Finset.subset_union_right)
  refine ⟨A ∪ B, order, ?_, ?_, ?_, hall, ?_, ?_, ?_⟩
  · rw [← Finset.union_assoc]
    exact hS.trans Finset.subset_union_left
  · rw [← Finset.union_assoc]
    exact Finset.union_subset hW (hB.trans Finset.sdiff_subset)
  · exact Finset.disjoint_union_right.mpr ⟨hd, hdis.mono_left Finset.subset_union_left⟩
  · simp [hadd, ReadoutEightCoreTally.add, h₁, h₃]
  · simp [hadd, ReadoutEightCoreTally.add, h₂, h₄]
  · simpa only [Finset.union_assoc] using ht

end PEPSProofs.ReadoutBorn.CheckerboardNine
