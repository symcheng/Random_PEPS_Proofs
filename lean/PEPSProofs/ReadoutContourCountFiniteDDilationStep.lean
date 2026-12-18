import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! Local growth of the closed neighborhood. New vertices can contribute
outward edges only after subtracting their contacts with the old set. -/

open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_closedSupportNeighborhood_iff {S : Finset V} {v : V} :
    v ∈ closedSupportNeighborhood G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  simp only [closedSupportNeighborhood, neighborhoodRing, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  grind

theorem closedSupportNeighborhood_insert (S : Finset V) {x : V}
    (hx : x ∈ closedSupportNeighborhood G S) :
    closedSupportNeighborhood G (insert x S) =
      closedSupportNeighborhood G S ∪ (G.neighborFinset x \ closedSupportNeighborhood G S) := by
  classical
  ext v
  simp only [mem_closedSupportNeighborhood_iff, Finset.mem_union, Finset.mem_sdiff,
    SimpleGraph.mem_neighborFinset, Finset.mem_insert]
  rw [mem_closedSupportNeighborhood_iff] at hx
  grind

private theorem sum_contacts_comm (R T : Finset V) :
    (∑ r ∈ R, (G.neighborFinset r ∩ T).card) = ∑ t ∈ T, (G.neighborFinset t ∩ R).card := by
  have h (U : Finset V) (v : V) : (G.neighborFinset v ∩ U).card =
      ∑ u ∈ U, if G.Adj v u then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext u
    simp [and_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ if_congr (G.adj_comm _ _) rfl rfl

/-- On a four-regular graph, adding disjoint sites increases the perimeter
by at most four per site minus twice their contacts with the previous set. -/
theorem supportBoundaryCount_union_add_contacts_le (R T : Finset V) (hRT : Disjoint R T)
    (hdeg : ∀ v, G.degree v = 4) :
    supportBoundaryCount G (R ∪ T) + 2 * (∑ t ∈ T, (G.neighborFinset t ∩ R).card) ≤
      supportBoundaryCount G R + 4 * T.card := by
  classical
  let out (W : Finset V) (v : V) := (G.neighborFinset v \ W).card
  let inc (W : Finset V) (v : V) := (G.neighborFinset v ∩ W).card
  have hOld (v : V) : out (R ∪ T) v + inc T v = out R v := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset v \ R) T
    have hDisj : (G.neighborFinset v \ R) ∩ T = G.neighborFinset v ∩ T := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, fun hz ↦ Finset.disjoint_left.mp hRT hz hh.2⟩, hh.2⟩⟩
    rw [Finset.sdiff_sdiff_left', ← Finset.sdiff_union_distrib, hDisj] at h
    exact h
  have hNew (v : V) : out (R ∪ T) v + inc R v ≤ 4 := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R
    rw [← SimpleGraph.degree, hdeg v] at h
    have hW : out (R ∪ T) v ≤ out R v := Finset.card_le_card
      (Finset.sdiff_subset_sdiff (fun _ hz ↦ hz) Finset.subset_union_left)
    exact (Nat.add_le_add_right hW _).trans_eq h
  have hSumOld : (∑ v ∈ R, out (R ∪ T) v) + (∑ v ∈ R, inc T v) = supportBoundaryCount G R := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hOld v
  have hSumNew : (∑ v ∈ T, out (R ∪ T) v) + (∑ v ∈ T, inc R v) ≤ 4 * T.card := by
    rw [← Finset.sum_add_distrib]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := T) (fun v _ ↦ hNew v)
  change (∑ v ∈ R ∪ T, out (R ∪ T) v) + 2 * (∑ v ∈ T, inc R v) ≤ _
  rw [Finset.sum_union hRT]
  have hContacts : (∑ v ∈ R, inc T v) = ∑ v ∈ T, inc R v := sum_contacts_comm G R T
  omega

end PEPSProofs.ReadoutBorn
