import PEPSProofs.ReadoutDeletionEightPlanEarlierDimer

/-! Complete the core after it already covers the connected support.
Greedy ordinary pairs and singletons leave precisely the degree-one
sites needed by the final leaf integration. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- After removing any part of the neighborhood containing the support,
every remaining vertex has a previously removed neighbor. -/
theorem readoutEight_earlierDegree_pos_of_support_subset (S R : Finset V) (hSR : S ⊆ R)
    {v : V} (hv : v ∈ closedSupportNeighborhood G S \ R) :
    0 < readoutEightEarlierDegree G R v := by
  obtain ⟨hW, hvR⟩ := Finset.mem_sdiff.mp hv
  rcases Finset.mem_union.mp hW with hS | hRing
  · exact (hvR (hSR hS)).elim
  · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hRing
    exact readoutEightEarlierDegree_pos R (hSR hw)
      ((G.mem_neighborFinset w v).mp (Finset.mem_sdiff.mp hvw).1).symm

omit [Fintype V] in
private theorem readoutEight_sdiff_union_card_lt {W R A : Finset V}
    (hA : A.Nonempty) (hAW : A ⊆ W \ R) :
    (W \ (R ∪ A)).card < (W \ R).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro v hv
    have h := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨h.1, fun hr ↦ h.2 (Finset.mem_union_left A hr)⟩
  · obtain ⟨v, hv⟩ := hA
    intro h
    have hw : v ∈ W \ (R ∪ A) := h.symm ▸ hAW hv
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right R hv)

/-- Once the initial square growth covers the support, extend the order
by ordinary pairs and singletons. The vertices left in the neighborhood
are degree-one there. -/
theorem readoutEight_complete_core (S R : Finset V) (hSR : S ⊆ R)
    (hDegree : ∀ v, G.degree v ≤ 4) :
    ∃ (C : Finset V) (order : ReadoutEightCoreOrder G R C),
      C ⊆ closedSupportNeighborhood G S \ R ∧ order.allPredecessors ∧
      order.tally.seedPairs = 0 ∧ order.tally.startupSingles = 0 ∧
      ∀ v ∈ closedSupportNeighborhood G S \ (R ∪ C),
        readoutEightEarlierDegree G (closedSupportNeighborhood G S) v = 1 := by
  classical
  let W := closedSupportNeighborhood G S
  suffices aux : ∀ n (R : Finset V), S ⊆ R → (W \ R).card = n →
      ∃ (C : Finset V) (order : ReadoutEightCoreOrder G R C),
        C ⊆ W \ R ∧ order.allPredecessors ∧ order.tally.seedPairs = 0 ∧
        order.tally.startupSingles = 0 ∧
        ∀ v ∈ W \ (R ∪ C), readoutEightEarlierDegree G W v = 1 from aux _ R hSR rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hSR hn
    have hExtend (A : Finset V) (hA : A.Nonempty) (hAW : A ⊆ W \ R)
        (block : ReadoutEightCoreBlock G R A) (hAll : block.allPredecessors)
        (hSeed : block.tally.seedPairs = 0) (hStart : block.tally.startupSingles = 0) :
        ∃ (C : Finset V) (order : ReadoutEightCoreOrder G R C),
          C ⊆ W \ R ∧ order.allPredecessors ∧ order.tally.seedPairs = 0 ∧
          order.tally.startupSingles = 0 ∧
          ∀ v ∈ W \ (R ∪ C), readoutEightEarlierDegree G W v = 1 := by
      have hLt := readoutEight_sdiff_union_card_lt hA hAW
      rw [hn] at hLt
      obtain ⟨C, tail, hCW, hAll', hSeed', hStart', hLeaves⟩ :=
        ih _ hLt (R ∪ A) (hSR.trans Finset.subset_union_left) rfl
      have hAC : Disjoint A C := by
        apply Finset.disjoint_left.mpr
        intro v hv hvc
        exact (Finset.mem_sdiff.mp (hCW hvc)).2 (Finset.mem_union_right R hv)
      refine ⟨A ∪ C, .step block hAC tail, ?_, ⟨hAll, hAll'⟩, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact hAW hv
        · have hh := Finset.mem_sdiff.mp (hCW hv)
          exact Finset.mem_sdiff.mpr ⟨hh.1, fun hr ↦ hh.2 (Finset.mem_union_left _ hr)⟩
      · simp only [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, hSeed, hSeed', Nat.zero_add]
      · simp only [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, hStart, hStart', Nat.zero_add]
      · simpa only [Finset.union_assoc] using hLeaves
    by_cases hPair : ∃ v ∈ W \ R, ∃ w ∈ W \ R, G.Adj v w
    · obtain ⟨v, hv, w, hw, hvw⟩ := hPair
      have hPairStep (v w : V) (hv : v ∈ W \ R) (hw : w ∈ W \ R)
          (hvw : G.Adj v w) (hOrder : readoutEightEarlierDegree G R v ≤ readoutEightEarlierDegree G R w) :
          ∃ (C : Finset V) (order : ReadoutEightCoreOrder G R C),
            C ⊆ W \ R ∧ order.allPredecessors ∧ order.tally.seedPairs = 0 ∧
            order.tally.startupSingles = 0 ∧
            ∀ v ∈ W \ (R ∪ C), readoutEightEarlierDegree G W v = 1 := by
        let P : ReadoutGraphDimer G := ⟨v, w, hvw⟩
        have hAW : P.sites ⊆ W \ R := by
          intro u hu
          change u ∈ ({v, w} : Finset V) at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          exact hu.elim (· ▸ hv) (· ▸ hw)
        have hDisj : Disjoint R P.sites := by
          apply Finset.disjoint_left.mpr
          intro t ht hP
          exact (Finset.mem_sdiff.mp (hAW hP)).2 ht
        have hPrev := readoutEight_earlierDegree_pos_of_support_subset (G := G) S R hSR hv
        obtain ⟨block, hAll, hTally⟩ := readoutEight_ordinary_dimer_block R P hDisj hDegree hPrev hOrder
        exact hExtend P.sites ⟨v, Finset.mem_insert_self _ _⟩ hAW block hAll
          (by rw [hTally]) (by rw [hTally])
      rcases le_total (readoutEightEarlierDegree G R v) (readoutEightEarlierDegree G R w) with h | h
      · exact hPairStep v w hv hw hvw h
      · exact hPairStep w v hw hv hvw.symm h
    · have hSub (v : V) (hv : v ∈ W \ R) : G.neighborFinset v ∩ W ⊆ G.neighborFinset v ∩ R := by
        intro w hw
        obtain ⟨hAdj, hwW⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_inter.mpr ⟨hAdj, ?_⟩
        by_contra hwR
        exact hPair ⟨v, hv, w, Finset.mem_sdiff.mpr ⟨hwW, hwR⟩, (G.mem_neighborFinset v w).mp hAdj⟩
      by_cases hSingle : ∃ v ∈ W \ R, 2 ≤ readoutEightEarlierDegree G W v
      · obtain ⟨v, hv, hLo⟩ := hSingle
        have hLow := hLo.trans (Finset.card_le_card (hSub v hv))
        have hHigh := (readoutEightEarlierDegree_le R v).trans (hDegree v)
        obtain ⟨block, hAll, hTally⟩ := readoutEight_ordinary_singleton_block R v hLow hHigh
        exact hExtend {v} (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hv) block hAll
          (by rw [hTally]) (by rw [hTally])
      · refine ⟨∅, .done R, Finset.empty_subset _, trivial, rfl, rfl, ?_⟩
        intro v hv
        rw [Finset.union_empty] at hv
        have hup : ¬ 2 ≤ readoutEightEarlierDegree G W v := fun h ↦ hSingle ⟨v, hv, h⟩
        have hlo : 0 < readoutEightEarlierDegree G W v := by
          obtain ⟨hV, hvR⟩ := Finset.mem_sdiff.mp hv
          rcases Finset.mem_union.mp hV with hS | hO
          · exact (hvR (hSR hS)).elim
          · obtain ⟨w, hw, hEdge⟩ := Finset.mem_biUnion.mp hO
            exact readoutEightEarlierDegree_pos W (Finset.mem_union_left _ hw)
              ((G.mem_neighborFinset w v).mp (Finset.mem_sdiff.mp hEdge).1).symm
        omega

end PEPSProofs.ReadoutBorn
