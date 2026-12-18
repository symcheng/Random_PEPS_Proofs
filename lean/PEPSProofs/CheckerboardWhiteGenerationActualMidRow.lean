import PEPSProofs.CheckerboardWhiteGenerationActualMidGeometry
import PEPSProofs.CheckerboardWhiteGenerationMidTorusRow

/-! The medium-size numerical row in the rotated canonical chart of an
actual torus cut. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- For five to 21 actual selected endpoints all with fresh input, one
root and canonical chart realize the medium-size row on the actual flags.
The local flags stay fixed as the old spectator count increases from four
to its actual value, so only the far-spectator factor changes. -/
theorem whiteMid_actual_torus_price_le (hL : 84 < L) (old : Cut (torusGraph L L))
    (hLow : 5 ≤ (old.selected.image Prod.fst).card)
    (hHigh : (old.selected.image Prod.fst).card ≤ 21)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      generationLocalPrice c ((old.selected.image Prod.fst).card - 1)
        (whiteGeneration_actual_flags old x c turns) = some cost ∧
      cost ≤ 9973808608969 := by
  have hNe : (old.selected.image Prod.fst).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,c,turns,hProfile,hArms,hMask⟩ := whiteMid_actual_torus_layout hL old hNe hHigh hFresh
  obtain ⟨baseCost,hBase,hBound⟩ := whiteMid_price_le c _ (whiteGeneration_actual_flags old x c turns)
    hMask (whiteGeneration_actual_flags_length old x c turns)
    (whiteGeneration_actual_flags_le old x c turns) (whiteFour_actual_flags_project old x c turns)
    (m := 5) (by decide)
  obtain ⟨cost,hPrice,hMono⟩ := generationLocalPrice_moreOld_le c (whiteGeneration_actual_flags old x c turns)
    (old₂ := (old.selected.image Prod.fst).card - 1) (by decide) (by omega) hBase
  exact ⟨x,hx,c,turns,cost,hProfile,hArms,hPrice,hMono.trans hBound⟩

end PEPSProofs.CheckerboardWhiteGeneration
