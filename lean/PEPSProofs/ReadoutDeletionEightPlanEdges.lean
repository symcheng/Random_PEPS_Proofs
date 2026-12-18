import PEPSProofs.ReadoutDeletionEightPlanTally

/-! Count predecessor edges by the increment in the real graph's
induced edge set as each block is appended. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Edges of the original graph with both endpoints in the set. -/
def readoutEightInducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : ℕ :=
  (G.induce (C : Set V)).edgeFinset.card

theorem readoutEightInducedEdgeCount_empty : readoutEightInducedEdgeCount G ∅ = 0 := by
  rw [readoutEightInducedEdgeCount, ← SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
  exact Finset.notMem_empty _ ((Finset.mem_filter.mp he).2 hv)

private theorem readoutEightInducedEdgeCount_union_le (hDegree : ∀ v, G.degree v ≤ 4)
    (R A : Finset V) :
    readoutEightInducedEdgeCount G (R ∪ A) ≤ readoutEightInducedEdgeCount G R + 4 * A.card := by
  classical
  let E (S : Finset V) := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S)
  have hE (S : Finset V) : (E S).card = readoutEightInducedEdgeCount G S :=
    SimpleGraph.card_filter_edgeFinset_toFinset_subset S
  let H := A.biUnion (fun v ↦ G.incidenceFinset v)
  have hSub : E (R ∪ A) ⊆ E R ∪ H := by
    intro e he
    have hBig := Finset.mem_filter.mp he
    by_cases hR : e.toFinset ⊆ R
    · exact Finset.mem_union_left H (Finset.mem_filter.mpr ⟨hBig.1, hR⟩)
    · obtain ⟨v, hv, hvR⟩ := Finset.not_subset.mp hR
      have hvA := (Finset.mem_union.mp (hBig.2 hv)).resolve_left hvR
      have hInc : e ∈ G.incidenceFinset v := by
        rw [SimpleGraph.incidenceFinset_eq_filter]
        exact Finset.mem_filter.mpr ⟨hBig.1, Sym2.mem_toFinset.mp hv⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvA, hInc⟩)
  have hH : H.card ≤ 4 * A.card := by
    calc
      _ ≤ ∑ v ∈ A, (G.incidenceFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A, 4 := Finset.sum_le_sum fun v _ ↦ (G.card_incidenceFinset_eq_degree v).trans_le (hDegree v)
      _ = _ := by simp [mul_comm]
  rw [← hE, ← hE]
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hH _))

/-- At an ordinary step the selected predecessor labels (plus the
dimer's internal edge) cover the induced edge increment. Starting
blocks are charged separately and require no such condition. -/
def ReadoutEightCoreBlock.allPredecessors {R A : Finset V} (block : ReadoutEightCoreBlock G R A) : Prop :=
  match block with
  | .seed _ => True
  | .startup .. => True
  | .singleton _ S .. =>
    readoutEightInducedEdgeCount G (R ∪ A) ≤ readoutEightInducedEdgeCount G R + S.card
  | .dimer _ _ i j .. =>
    readoutEightInducedEdgeCount G (R ∪ A) ≤ readoutEightInducedEdgeCount G R + (i + j + 1)

def ReadoutEightCoreOrder.allPredecessors {R C : Finset V} (order : ReadoutEightCoreOrder G R C) : Prop :=
  match order with
  | .done _ => True
  | .step block _ tail => block.allPredecessors ∧ tail.allPredecessors

private theorem block_edgeCount {R A : Finset V} (block : ReadoutEightCoreBlock G R A)
    (hDegree : ∀ v, G.degree v ≤ 4) (hc : block.allPredecessors) :
    readoutEightInducedEdgeCount G (R ∪ A) ≤ readoutEightInducedEdgeCount G R +
      block.tally.ordinaryEdges + 4 * block.tally.startupSites := by
  cases block with
  | seed P =>
    have hA : P.sites.card = 2 := Finset.card_pair_eq_two_iff.mpr (G.ne_of_adj P.adjacent)
    simpa only [ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupSites, hA, Nat.add_zero] using
      readoutEightInducedEdgeCount_union_le hDegree R P.sites
  | startup v S hS hi =>
    simpa only [ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupSites,
      Finset.card_singleton, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
      readoutEightInducedEdgeCount_union_le hDegree R {v}
  | singleton v S hS hi hi' => simpa [ReadoutEightCoreBlock.allPredecessors, ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupSites] using hc
  | dimer P S i j hi hij hj hcL hcR hS =>
    simpa [ReadoutEightCoreBlock.allPredecessors, ReadoutEightCoreBlock.tally, ReadoutEightCoreTally.startupSites] using hc

/-- Telescoping the induced edge increments: only edges paid by
starting blocks can fall outside the ordinary charge. -/
theorem ReadoutEightCoreOrder.inducedEdgeCount_le {R C : Finset V} (order : ReadoutEightCoreOrder G R C)
    (hDegree : ∀ v, G.degree v ≤ 4) (hc : order.allPredecessors) :
    readoutEightInducedEdgeCount G (R ∪ C) ≤ readoutEightInducedEdgeCount G R +
      order.tally.ordinaryEdges + 4 * order.tally.startupSites := by
  induction order with
  | done R =>
    simp [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.startupSites]
  | @step R A C block hAC tail ih =>
    have hLocal := block_edgeCount block hDegree hc.1
    have hTail := ih hc.2
    rw [Finset.union_assoc] at hTail
    simp only [ReadoutEightCoreOrder.tally, ReadoutEightCoreTally.add, ReadoutEightCoreTally.startupSites] at *
    omega

theorem ReadoutEightCoreOrder.inducedEdgeCount_le_of_empty {C : Finset V}
    (order : ReadoutEightCoreOrder G ∅ C) (hDegree : ∀ v, G.degree v ≤ 4) (hc : order.allPredecessors) :
    readoutEightInducedEdgeCount G C ≤ order.tally.ordinaryEdges + 4 * order.tally.startupSites := by
  simpa only [Finset.empty_union, readoutEightInducedEdgeCount_empty, Nat.zero_add] using
    order.inducedEdgeCount_le hDegree hc

end PEPSProofs.ReadoutBorn
