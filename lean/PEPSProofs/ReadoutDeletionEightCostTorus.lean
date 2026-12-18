import PEPSProofs.ReadoutDeletionEightCostPerimeter
import PEPSProofs.ReadoutDeletionEightPlanTorusCore
import PEPSProofs.ReadoutDeletionEightShapeLeafTariff

/-! The actual torus geometry supplies the near-half denominator costs
with the same core, perimeter and true-leaf terms as the shape bound. -/

open TNLean.PEPS (TorusVertex torusGraph)
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "Q" => torusGraph L L

/-- Degree-one vertices of the full closed support neighborhood. -/
def readoutEightTrueLeafCount (S : Finset TV) : ℕ :=
  ((closedSupportNeighborhood Q S).filter fun v ↦
    readoutEightEarlierDegree Q (closedSupportNeighborhood Q S) v = 1).card

/-- The (D\ge6) original full/ball denominator costs, with the
startup prefactor and the manuscript's shape tariff. -/
theorem readoutEight_torus_nearHalf_costs {D : ℕ} (hD : 6 ≤ D) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : TV → Option (Fin 2)) (B S : Finset TV) (hCard : 2 ≤ S.card)
    (hConn : ((Q).induce (S : Set TV)).Connected) :
    ∃ (C : Finset TV) (cost : ReadoutNearHalfCosts (G := Q) (D := D) q h B S C),
      S ⊆ C ∧ C ⊆ closedSupportNeighborhood Q S ∧
      cost.combined ≤ readoutEightCoreStartupPrefactor *
        ENNReal.ofReal (readoutEightDeletionPerimeterTariff (closedSupportNeighborhood Q S).card
          (supportBoundaryCount Q (closedSupportNeighborhood Q S)) (readoutEightTrueLeafCount S)) := by
  let W := closedSupportNeighborhood Q S
  obtain ⟨C, order, hSC, hCW, hAll, hSeed, hStart, hLeaves⟩ := readoutEight_torus_core_order S hCard hConn
  have hDegree (v : TV) : (Q).degree v = 4 := torus_degree_four v
  have hPer := readoutEight_boundary_core_add_leaves Q S C hSC hCW hDegree hLeaves
  let cost := ReadoutNearHalfCosts.ofCoreOrder hD hq hq₁ h B S C hSC hCW order
  refine ⟨C, cost, hSC, hCW, ?_⟩
  have hCost := ReadoutNearHalfCosts.ofCoreOrder_combined_le_perimeter hD hq hq₁ h B S C hSC hCW
    order hDegree hAll hSeed.le hStart.le hPer
  have hLeafBound : (W \ C).card ≤ readoutEightTrueLeafCount S := by
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hLeaves v hv⟩
  refine hCost.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le)
  unfold readoutEightDeletionPerimeterTariff
  gcongr
  norm_num

end PEPSProofs.ReadoutBorn
