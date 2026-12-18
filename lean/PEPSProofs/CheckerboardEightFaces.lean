import PEPSProofs.CheckerboardEightStrips
import PEPSProofs.CheckerboardEightMargin
import PEPSProofs.CheckerboardNineFaceCounts
import PEPSProofs.ReadoutDeletionEightPlanEdges

/-! Turn and exterior-edge sums in the normalization of the checkerboard certificate.
Each top-left face occurs in eight orientations. Each ring edge is counted twice. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open CheckerboardNine (oriented)
open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "Γ" => torusGraph L L

def turn (w : ReadoutEightWindow) : ℤ := orbit readoutEightWindowTurn w

def outside (w : ReadoutEightWindow) : ℤ := orbit readoutEightWindowOutsideEdges w

def localEdges (w : ReadoutEightWindow) : ℝ :=
  2 * (readoutEightWindowOccupied w : ℝ) + (readoutEightWindowBoundary w : ℝ) / 2 +
    (outside w : ℝ) / 16

omit [Fact (2 < L)] in
theorem sum_orbit (S : Finset TV) (f : ReadoutEightWindow → ℤ)
    {z : ℝ} (h : ∀ i : Fin 8, ∑ x, (f (oriented S i x) : ℝ) = z) :
    (∑ x, (orbit f (readoutEightTorusWord S x) : ℝ)) = 8 * z := by
  simp only [orbit_eq, Int.cast_sum]
  rw [Finset.sum_comm]
  change (∑ i : Fin 8, ∑ x, (f (oriented S i x) : ℝ)) = _
  simp [h]

theorem turns (S : Finset TV) :
    (∑ x, (turn (readoutEightTorusWord S x) : ℝ)) = -32 * readoutEightTorusEuler S := by
  refine (sum_orbit S readoutEightWindowTurn (CheckerboardNine.sum_turn S)).trans ?_
  ring

theorem ring_edges (S : Finset TV) :
    (∑ x, (outside (readoutEightTorusWord S x) : ℝ)) =
      16 * (readoutEightInducedEdgeCount Γ (neighborhoodRing Γ S) : ℝ) := by
  refine (sum_orbit S readoutEightWindowOutsideEdges (CheckerboardNine.sum_outside S)).trans ?_
  unfold readoutEightInducedEdgeCount
  ring

theorem neighborhood_edges (S : Finset TV) :
    2 * readoutEightInducedEdgeCount Γ (closedSupportNeighborhood Γ S) =
      4 * S.card + supportBoundaryCount Γ S + 2 * readoutEightInducedEdgeCount Γ (neighborhoodRing Γ S) := by
  have hd : Disjoint S (neighborhoodRing Γ S) := by
    refine Finset.disjoint_left.mpr fun x hx h ↦ ?_
    have h₁ := (readoutEight_torusColor_eq_one_iff S x).mpr hx
    have h₀ := (CheckerboardNine.color_zero S x).mpr h
    exact one_ne_zero (h₁.symm.trans h₀)
  have hn : (closedSupportNeighborhood Γ S).card = S.card + (neighborhoodRing Γ S).card :=
    Finset.card_union_of_disjoint hd
  have hw := supportBoundaryCount_add_twice_internal Γ (closedSupportNeighborhood Γ S)
  simp only [torus_degree_four, Finset.sum_const, smul_eq_mul, hn] at hw
  have hr := readoutEight_ring_degree_identity Γ S torus_degree_four
  unfold readoutEightInducedEdgeCount
  omega

theorem sum_localEdges (S : Finset TV) :
    ∑ x, localEdges (readoutEightTorusWord S x) =
      (readoutEightInducedEdgeCount Γ (closedSupportNeighborhood Γ S) : ℝ) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (neighborhood_edges S)
  push_cast at h
  simp only [localEdges, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ring_edges]
  rw [← Int.cast_sum, CheckerboardNine.sum_occupied, ← Int.cast_sum, CheckerboardNine.sum_boundary]
  push_cast
  linarith only [h]

def localEuler (w : ReadoutEightWindow) : ℝ :=
  4 * (450079 / 10000000) * (-(turn w : ℝ) / 32 + readoutEightWindowHoleFour w)

theorem sum_localEuler (S : Finset TV) :
    ∑ x, localEuler (readoutEightTorusWord S x) = eulerCharge S := by
  simp only [localEuler, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_neg_distrib, turns]
  rw [← Int.cast_sum, CheckerboardNine.sum_hole_four, eulerCharge]
  push_cast
  ring

end PEPSProofs.ReadoutBorn.CheckerboardEight
