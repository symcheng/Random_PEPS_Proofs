import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! A coarse closed-neighborhood perimeter bound adequate for the large-D
readout rate. Each outside neighbor contributes at most three new edges. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Oriented outward edges, counted once from their occupied endpoint. -/
def supportBoundaryCount (S : Finset V) : ℕ :=
  ∑ v ∈ S, (G.neighborFinset v \ S).card

/-- Vertices adjacent to the support but outside it. -/
def neighborhoodRing (S : Finset V) : Finset V :=
  S.biUnion fun v ↦ G.neighborFinset v \ S

def closedSupportNeighborhood (S : Finset V) : Finset V :=
  S ∪ neighborhoodRing G S

private theorem support_disjoint_ring (S : Finset V) : Disjoint S (neighborhoodRing G S) := by
  apply Finset.disjoint_left.mpr
  intro v hv hR
  obtain ⟨_, _, hw⟩ := Finset.mem_biUnion.mp hR
  exact (Finset.mem_sdiff.mp hw).2 hv

theorem neighborhoodRing_card_le (S : Finset V) :
    (neighborhoodRing G S).card ≤ supportBoundaryCount G S :=
  Finset.card_biUnion_le

theorem closedSupportNeighborhood_card_le (S : Finset V) :
    (closedSupportNeighborhood G S).card ≤ S.card + supportBoundaryCount G S := by
  rw [closedSupportNeighborhood, Finset.card_union_of_disjoint (support_disjoint_ring G S)]
  exact Nat.add_le_add_left (neighborhoodRing_card_le G S) _

theorem closedSupportNeighborhood_card_le_five_mul (S : Finset V)
    (hDegree : ∀ v, G.degree v = 4) :
    (closedSupportNeighborhood G S).card ≤ 5 * S.card := by
  have hB : supportBoundaryCount G S ≤ 4 * S.card := calc
    _ ≤ ∑ v ∈ S, (4 : ℕ) := Finset.sum_le_sum fun v _ ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_subset (s := G.neighborFinset v) (t := S))
      change (G.neighborFinset v \ S).card ≤ G.degree v at hle
      exact hle.trans_eq (hDegree v)
    _ = _ := by simp [mul_comm]
  exact (closedSupportNeighborhood_card_le G S).trans (by omega)

/-- On a four-regular graph the closed neighborhood has at most three
times the original number of outward edges. No connectedness or
non-wrapping assumption is needed. -/
theorem closedSupportNeighborhood_boundary_le (S : Finset V)
    (hDegree : ∀ v, G.degree v = 4) :
    supportBoundaryCount G (closedSupportNeighborhood G S) ≤ 3 * supportBoundaryCount G S := by
  let W := closedSupportNeighborhood G S
  let B := neighborhoodRing G S
  have hZero (v) (hv : v ∈ S) : (G.neighborFinset v \ W).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    intro u hu
    by_cases hS : u ∈ S
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_sdiff.mpr ⟨hu, hS⟩⟩)
  have hRing (v) (hv : v ∈ B) : (G.neighborFinset v \ W).card ≤ 3 := by
    obtain ⟨u, hu, hMem⟩ := Finset.mem_biUnion.mp hv
    have hAdj := (G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hMem).1
    have hu' : u ∈ G.neighborFinset v ∩ W :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr hAdj.symm, Finset.mem_union_left _ hu⟩
    have hPos := Finset.card_pos.mpr ⟨u, hu'⟩
    have hAdd := Finset.card_sdiff_add_card_inter (G.neighborFinset v) W
    rw [← SimpleGraph.degree, hDegree v] at hAdd
    omega
  calc
    supportBoundaryCount G W =
        (∑ v ∈ S, (G.neighborFinset v \ W).card) + ∑ v ∈ B, (G.neighborFinset v \ W).card := by
      change (∑ v ∈ S ∪ B, (G.neighborFinset v \ W).card) = _
      exact Finset.sum_union (support_disjoint_ring G S)
    _ ≤ 3 * B.card := by
      rw [Finset.sum_eq_zero hZero, zero_add]
      calc
        _ ≤ ∑ v ∈ B, (3 : ℕ) := Finset.sum_le_sum hRing
        _ = _ := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 3 (neighborhoodRing_card_le G S)

end PEPSProofs.ReadoutBorn
