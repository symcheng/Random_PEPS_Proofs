import PEPSProofs.ReadoutContourCountWideDilation

/-! Boundary multiplicities in the triangle of `fd:sec:toruscontours`,
used for the affine bound in `bias:eq:contourcriterion`. -/

namespace PEPSProofs.BiasConstant

open PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count the boundary edges by their exterior endpoints. -/
theorem boundary_as_sum (S : Finset V) :
    supportBoundaryCount G S = ∑ u ∈ neighborhoodRing G S, (G.neighborFinset u ∩ S).card := by
  calc
    supportBoundaryCount G S = ∑ v ∈ S, ∑ u ∈ neighborhoodRing G S,
        if u ∈ G.neighborFinset v \ S then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      have h : G.neighborFinset v \ S ⊆ neighborhoodRing G S :=
        Finset.subset_biUnion_of_mem (fun w ↦ G.neighborFinset w \ S) hv
      rw [Finset.inter_eq_right.mpr h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨_, _, hw⟩ := Finset.mem_biUnion.mp hu
      have hout := (Finset.mem_sdiff.mp hw).2
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hout,
        not_false_eq_true, and_true, Finset.mem_inter]
      rw [and_comm, G.adj_comm v u]

/-- Each exterior vertex accounts for at most four boundary edges,
so the excess multiplicity satisfies `4k ≤ 3b`. -/
theorem ring_multiplicity (S : Finset V) (h : ∀ v, G.degree v = 4) :
    4 * (supportBoundaryCount G S - (neighborhoodRing G S).card) ≤
      3 * supportBoundaryCount G S := by
  have hb : supportBoundaryCount G S ≤ 4 * (neighborhoodRing G S).card := by
    rw [boundary_as_sum]
    calc
      _ ≤ ∑ _u ∈ neighborhoodRing G S, (4 : ℕ) := by
        apply Finset.sum_le_sum
        intro u _
        rw [← h u, SimpleGraph.degree]
        exact Finset.card_le_card Finset.inter_subset_left
      _ = _ := by simp [mul_comm]
  omega

end PEPSProofs.BiasConstant
