import PEPSProofs.ReadoutDeletionEightPlanEdges
import TNLean.PEPS.Examples.HoneycombCluster

/-! All earlier neighbors give native closed-leg registers, and their
number bounds the increment of the induced edge count. -/

open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def readoutEightEarlierDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ R).card

theorem readoutEightEarlierDegree_pos {v w : V} (R : Finset V) (hw : w ∈ R) (hAdj : G.Adj v w) :
    0 < readoutEightEarlierDegree G R v :=
  Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hAdj, hw⟩⟩

/-- The complete native register of earlier incident edges is in
bijection with the earlier neighbors. -/
theorem readoutEight_earlierLegs (R : Finset V) (v : V) :
    ∃ S : Finset (IncidentEdge G v), S.card = readoutEightEarlierDegree G R v ∧
      ReadoutEightClosedLegs G v R S := by
  let E := G.neighborFinset v ∩ R
  let e : E ↪ IncidentEdge G v :=
    ⟨fun w ↦ (incidentEdgeEquivNeighborFinset G v).symm ⟨w.val, (Finset.mem_inter.mp w.property).1⟩,
      fun a b h ↦ Subtype.ext (congrArg (fun u : G.neighborFinset v ↦ u.val) ((incidentEdgeEquivNeighborFinset G v).symm.injective h))⟩
  refine ⟨E.attach.map e, by simp [readoutEightEarlierDegree, E], ?_⟩
  intro f hf
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hf
  have hw := Finset.mem_inter.mp w.property
  have hAdj := (G.mem_neighborFinset v w.val).mp hw.1
  have hOther : (ManyBody.Edge.ofAdj hAdj).val.1 = w.val ∨ (ManyBody.Edge.ofAdj hAdj).val.2 = w.val :=
    (ManyBody.Edge.ofAdj_endpoints hAdj).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1)
  exact ⟨w.val, G.ne_of_adj hAdj, hw.2, ⟨⟨ManyBody.Edge.ofAdj hAdj, hOther⟩, rfl⟩⟩

theorem readoutEightEarlierDegree_le (R : Finset V) (v : V) :
    readoutEightEarlierDegree G R v ≤ G.degree v :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree v)

/-- New edges at a block are either internal to it or accounted for
by an earlier neighbor at one of its sites. -/
theorem readoutEightInducedEdgeCount_union_le_earlier (R A : Finset V) :
    readoutEightInducedEdgeCount G (R ∪ A) ≤ readoutEightInducedEdgeCount G R +
      readoutEightInducedEdgeCount G A + ∑ v ∈ A, readoutEightEarlierDegree G R v := by
  classical
  let E (S : Finset V) := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S)
  have hE (S : Finset V) : (E S).card = readoutEightInducedEdgeCount G S :=
    SimpleGraph.card_filter_edgeFinset_toFinset_subset S
  let N (v : V) := (G.neighborFinset v ∩ R).image (fun w ↦ s(v, w))
  have hCross {v w : V} (hv : v ∈ A) (hw : w ∈ R) (hAdj : G.Adj v w) :
      s(v, w) ∈ A.biUnion N :=
    Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ <|
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hAdj, hw⟩⟩
  have hSub : E (R ∪ A) ⊆ (E R ∪ E A) ∪ A.biUnion N := by
    intro e he
    induction e using Sym2.ind with
    | _ v w =>
      have he' := Finset.mem_filter.mp he
      have hAdj := (SimpleGraph.mem_edgeFinset (G := G)).mp he'.1
      change G.Adj v w at hAdj
      have hv := he'.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v w))
      have hw := he'.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right v w))
      rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨he'.1, by simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff] using And.intro hv hw⟩))
      · have hCross' := hCross hw hv hAdj.symm
        exact Finset.mem_union_right _ (by simpa only [Sym2.eq_swap] using hCross')
      · exact Finset.mem_union_right _ (hCross hv hw hAdj)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨he'.1, by simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff] using And.intro hv hw⟩))
  have hN : (A.biUnion N).card ≤ ∑ v ∈ A, readoutEightEarlierDegree G R v :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  rw [← hE, ← hE, ← hE]
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) hN))

theorem readoutEightInducedEdgeCount_singleton (v : V) :
    readoutEightInducedEdgeCount G {v} = 0 := by
  rw [readoutEightInducedEdgeCount, ← SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have h := Finset.mem_filter.mp he
    have hx := Finset.mem_singleton.mp (h.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
    have hy := Finset.mem_singleton.mp (h.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)))
    have hAdj := SimpleGraph.mem_edgeFinset.mp h.1
    change G.Adj x y at hAdj
    exact G.ne_of_adj hAdj (hx.trans hy.symm)

theorem readoutEightInducedEdgeCount_pair_le (v w : V) :
    readoutEightInducedEdgeCount G {v, w} ≤ 1 := by
  rw [readoutEightInducedEdgeCount, ← SimpleGraph.card_filter_edgeFinset_toFinset_subset]
  have hs : (G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ ({v, w} : Finset V))) ⊆ {s(v, w)} := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have h := Finset.mem_filter.mp he
      have hx := h.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
      have hy := h.2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
      have hAdj := SimpleGraph.mem_edgeFinset.mp h.1
      change G.Adj x y at hAdj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (G.ne_of_adj hAdj (hx.trans hy.symm)).elim
      · simp [hx, hy]
      · simp [hx, hy, Sym2.eq_swap]
      · exact (G.ne_of_adj hAdj (hx.trans hy.symm)).elim
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

/-- A site with two or more earlier neighbors is an ordinary
singleton, with every earlier label accounted for. -/
theorem readoutEight_ordinary_singleton_block (R : Finset V) (v : V)
    (hlo : 2 ≤ readoutEightEarlierDegree G R v) (hhi : readoutEightEarlierDegree G R v ≤ 4) :
    ∃ block : ReadoutEightCoreBlock G R {v},
      block.allPredecessors ∧ block.tally = ⟨0, 0, 1, readoutEightEarlierDegree G R v⟩ := by
  obtain ⟨S, hS, hClosed⟩ := readoutEight_earlierLegs (G := G) R v
  let block := ReadoutEightCoreBlock.singleton v S hClosed (hS.symm ▸ hlo) (hS.symm ▸ hhi)
  refine ⟨block, ?_, ?_⟩
  · have h := readoutEightInducedEdgeCount_union_le_earlier (G := G) R {v}
    rw [readoutEightInducedEdgeCount_singleton (G := G), Finset.sum_singleton, Nat.add_zero, ← hS] at h
    exact h
  · simp only [block, ReadoutEightCoreBlock.tally, hS]

end PEPSProofs.ReadoutBorn
