import PEPSProofs.ReadoutContourCountFiniteDDilation
import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! Exterior degree identities for the (D=6) support tariff. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem readoutEight_ring_disjoint (S : Finset V) :
    Disjoint S (neighborhoodRing G S) := by
  apply Finset.disjoint_left.mpr
  rintro x hx hRing
  obtain ⟨_, _, hn⟩ := Finset.mem_biUnion.mp hRing
  exact (Finset.mem_sdiff.mp hn).2 hx

private theorem readoutEight_outward_eq_contacts (S : Finset V) (v : V) (hv : v ∈ S) :
    (G.neighborFinset v \ S).card = (G.neighborFinset v ∩ neighborhoodRing G S).card := by
  apply congrArg Finset.card
  ext x
  constructor
  · intro h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1, Finset.mem_biUnion.mpr ⟨v, hv, h⟩⟩
  · intro h
    have hx := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨hx.1, fun hs ↦ Finset.disjoint_left.mp (readoutEight_ring_disjoint G S) hs hx.2⟩

private theorem readoutEight_sum_ring_contacts (S : Finset V) :
    ∑ v ∈ neighborhoodRing G S, (G.neighborFinset v ∩ S).card = supportBoundaryCount G S := by
  classical
  have hContact (T : Finset V) (v : V) :
      (G.neighborFinset v ∩ T).card = ∑ u ∈ T, if G.Adj v u then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext u
    simp [and_comm]
  unfold supportBoundaryCount
  conv_rhs => apply Finset.sum_congr rfl (readoutEight_outward_eq_contacts G S)
  simp only [hContact]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ if_congr (G.adj_comm w v) rfl rfl

/-- The exterior ring's boundary splits exactly into bonds entering the
support and bonds leaving its whole closed neighborhood. -/
theorem readoutEight_ring_boundary_eq (S : Finset V) :
    supportBoundaryCount G (neighborhoodRing G S) =
      supportBoundaryCount G S + supportBoundaryCount G (closedSupportNeighborhood G S) := by
  classical
  let O := neighborhoodRing G S
  let W := closedSupportNeighborhood G S
  have hZero (v : V) (hv : v ∈ S) : (G.neighborFinset v \ W).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    intro x hx
    exact (mem_closedSupportNeighborhood_iff G).2 (Or.inr ⟨v, hv, (G.mem_neighborFinset v x).mp hx⟩)
  have hW : supportBoundaryCount G W = ∑ v ∈ O, (G.neighborFinset v \ W).card := by
    change (∑ v ∈ S ∪ O, (G.neighborFinset v \ W).card) = _
    rw [Finset.sum_union (readoutEight_ring_disjoint G S), Finset.sum_eq_zero hZero, zero_add]
  have hSplit (v : V) :
      (G.neighborFinset v \ O).card =
        (G.neighborFinset v ∩ S).card + (G.neighborFinset v \ W).card := by
    have hSet : G.neighborFinset v \ O = (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v \ W) := by
      ext x
      have hDisj : x ∈ S → x ∉ neighborhoodRing G S :=
        fun hx hRing ↦ Finset.disjoint_left.mp (readoutEight_ring_disjoint G S) hx hRing
      simp only [W, closedSupportNeighborhood, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, O]
      tauto
    rw [hSet, Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left O (Finset.mem_inter.mp hx1).2)
  change (∑ v ∈ O, (G.neighborFinset v \ O).card) = _
  simp_rw [hSplit, Finset.sum_add_distrib]
  change (∑ v ∈ neighborhoodRing G S, (G.neighborFinset v ∩ S).card) + _ = _
  rw [readoutEight_sum_ring_contacts, hW]

/-- The paper's (b(N[S])+b+2e_O=4\beta), with edges counted once. -/
theorem readoutEight_ring_degree_identity (S : Finset V) (hDegree : ∀ v, G.degree v = 4) :
    supportBoundaryCount G (closedSupportNeighborhood G S) + supportBoundaryCount G S +
      2 * (G.induce (neighborhoodRing G S : Set V)).edgeFinset.card =
      4 * (neighborhoodRing G S).card := by
  have h := supportBoundaryCount_add_twice_internal G (neighborhoodRing G S)
  have hDegreeSum : ∑ v ∈ neighborhoodRing G S, G.degree v = 4 * (neighborhoodRing G S).card := by
    simp [hDegree, mul_comm]
  rw [readoutEight_ring_boundary_eq, hDegreeSum, Nat.add_comm (supportBoundaryCount G S)] at h
  exact h

end Graph

end PEPSProofs.ReadoutBorn
