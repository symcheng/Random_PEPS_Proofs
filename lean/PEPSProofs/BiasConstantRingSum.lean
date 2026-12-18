import PEPSProofs.BiasConstantRingEdges

/-! Directed edge costs for the exterior ring. The coefficient of `j` is
twice the number of ring edges by the degree identity in the proof of
`fd:eq:seven-dilation`. -/

namespace PEPSProofs.BiasConstant

open PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Costs on the support, across its boundary and within its exterior ring. -/
def ringCost (S : Finset V) (a c j : ℝ) (v u : V) : ℝ :=
  if v ∈ S then (if u ∈ S then a else c)
  else if u ∈ S then c
  else if v ∈ neighborhoodRing G S ∧ u ∈ neighborhoodRing G S then j else 0

theorem ringCost_symm (S : Finset V) (a c j : ℝ) (v u : V) :
    ringCost G S a c j v u = ringCost G S a c j u v := by
  by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;> simp [ringCost, hv, hu, and_comm]

private theorem support_cost (S : Finset V) (a c : ℝ) (h : ∀ v, G.degree v = 4) :
    (∑ v, ∑ u ∈ G.neighborFinset v, if v ∈ S then (if u ∈ S then a else c) else 0) =
      4 * S.card * a + supportBoundaryCount G S * (c - a) := by
  have hcost (u : V) : (if u ∈ S then a else c) = a + (if u ∉ S then c - a else 0) := by
    by_cases hu : u ∈ S <;> simp [hu]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hcost, Finset.sum_add_distrib,
    Finset.filter_notMem_eq_sdiff, Finset.sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, h, supportBoundaryCount, Nat.cast_sum, Finset.sum_mul]
  ring

private theorem disjoint_ring (S : Finset V) : Disjoint S (neighborhoodRing G S) := by
  apply Finset.disjoint_left.mpr
  intro v hv hR
  obtain ⟨_, _, hw⟩ := Finset.mem_biUnion.mp hR
  exact (Finset.mem_sdiff.mp hw).2 hv

/-- Start with cost `j` inside the closed neighborhood and correct the
edges leaving the support and those entering it from the ring. -/
private theorem ringCost_split (S : Finset V) (a c j : ℝ) (v u : V) (hvu : G.Adj v u) :
    ringCost G S a c j v u =
      (if v ∈ closedSupportNeighborhood G S then
        (if u ∈ closedSupportNeighborhood G S then j else 0) else 0) +
      (if v ∈ S then (if u ∈ S then a - j else c - j) else 0) +
      (if v ∈ neighborhoodRing G S then (if u ∈ S then c - j else 0) else 0) := by
  have outside {x y : V} (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y) :
      y ∈ neighborhoodRing G S :=
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩⟩
  by_cases hv : v ∈ S
  · have hR := Finset.disjoint_left.mp (disjoint_ring G S) hv
    by_cases hu : u ∈ S
    · simp [ringCost, closedSupportNeighborhood, hv, hu, hR]
    · simp [ringCost, closedSupportNeighborhood, hv, hu, outside hv hu hvu]
  · by_cases hu : u ∈ S
    · simp [ringCost, closedSupportNeighborhood, hv, hu, outside hu hv hvu.symm]
    · simp [ringCost, closedSupportNeighborhood, hv, hu, ite_and]

private theorem entering_cost (S : Finset V) (x : ℝ) :
    (∑ v, ∑ u ∈ G.neighborFinset v,
      if v ∈ neighborhoodRing G S then (if u ∈ S then x else 0) else 0) =
      supportBoundaryCount G S * x := by
  rw [boundary_as_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_sum, Finset.sum_mul]

/-- The directed sum counts every undirected edge twice, including the
boundary edges reached from either side. -/
theorem ring_sum (S : Finset V) (a c j : ℝ) (h : ∀ v, G.degree v = 4) :
    let b : ℝ := supportBoundaryCount G S
    let β : ℝ := (neighborhoodRing G S).card
    let d : ℝ := supportBoundaryCount G (closedSupportNeighborhood G S)
    (∑ v, ∑ u ∈ G.neighborFinset v, ringCost G S a c j v u) =
      (4 * S.card - b) * a + (2 * b) * c + (4 * β - b - d) * j := by
  dsimp only
  have hsplit := Finset.sum_congr (Eq.refl (Finset.univ : Finset V)) fun v _ ↦
    Finset.sum_congr (Eq.refl (G.neighborFinset v)) fun u hu ↦
      ringCost_split G S a c j v u ((G.mem_neighborFinset v u).mp hu)
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  rw [support_cost G _ j 0 h, support_cost G S (a - j) (c - j) h, entering_cost,
    closedSupportNeighborhood, Finset.card_union_of_disjoint (disjoint_ring G S), Nat.cast_add]
  ring

end PEPSProofs.BiasConstant
