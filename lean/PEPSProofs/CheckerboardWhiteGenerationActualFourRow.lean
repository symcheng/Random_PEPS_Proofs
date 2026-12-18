import PEPSProofs.CheckerboardWhiteGenerationActualFourGeometry
import PEPSProofs.CheckerboardWhiteGenerationFourTheorem

/-! The fourth numerical row applied to a four-site selection in the
rotated canonical chart of its actual torus cut. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- If the four actual selected endpoints all have fresh input, one has
a canonical chart whose actual selected/deleted layout satisfies the
certified fourth numerical row. -/
theorem whiteFour_actual_torus_price_le (hL : 12 < L) (old : Cut (torusGraph L L))
    (hCard : (old.selected.image Prod.fst).card = 4)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      generationLocalPrice c 3 (whiteGeneration_actual_flags old x c turns) = some cost ∧
      cost ≤ 9719839789916 := by
  obtain ⟨x,hx,c,turns,hProfile,hArms,hMask⟩ := whiteFour_actual_torus_layout hL old hCard hFresh
  obtain ⟨cost,hPrice,hBound⟩ := whiteFour_price_le c _ (whiteGeneration_actual_flags old x c turns)
    hMask (whiteGeneration_actual_flags_length old x c turns)
    (whiteGeneration_actual_flags_le old x c turns) (whiteFour_actual_flags_project old x c turns)
  exact ⟨x,hx,c,turns,cost,hProfile,hArms,hPrice,hBound⟩

end PEPSProofs.CheckerboardWhiteGeneration
