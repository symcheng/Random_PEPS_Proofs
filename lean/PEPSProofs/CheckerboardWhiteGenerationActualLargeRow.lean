import PEPSProofs.CheckerboardWhiteGenerationActualLayout
import PEPSProofs.CheckerboardWhiteGenerationLargeTheorem

/-! The unrestricted numerical row in the canonical chart of an actual
torus cut with at least 22 selected endpoints. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- Every selected root with fresh input admits the large-row bound. In
its canonical chart, the exponent of the far-spectator charge counts
exactly the other selected endpoints outside the fresh arms' neighborhood. -/
theorem whiteLarge_actual_torus_price_le_at (hL : 5 ≤ L) (old : Cut (torusGraph L L))
    (hCard : 22 ≤ (old.selected.image Prod.fst).card) (x : TorusVertex L L)
    (hx : x ∈ old.selected.image Prod.fst) (hFresh : (old.freshNeighbors x).Nonempty) :
    ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      (((old.selected.image Prod.fst).erase x) \
        ((old.freshNeighbors x).biUnion fun b ↦ (torusGraph L L).neighborFinset b)).card =
        (old.selected.image Prod.fst).card - 1 - (whiteGeneration_actual_flags old x c turns).count 1 ∧
      generationLocalPrice c ((old.selected.image Prod.fst).card - 1)
        (whiteGeneration_actual_flags old x c turns) = some cost ∧
      cost ≤ 9684626851690 := by
  obtain ⟨c,turns,hProfile,hArms⟩ := whiteGeneration_actual_case (by omega) old x hx hFresh
  obtain ⟨cost,hPrice,hBound⟩ := whiteLarge_all_prices_le c (whiteGeneration_actual_flags old x c turns)
    (whiteGeneration_actual_flags_length old x c turns)
    (whiteGeneration_actual_flags_le old x c turns) hCard
  refine ⟨c,turns,cost,hProfile,hArms,?_,hPrice,hBound⟩
  have hOutside : ((old.selected.image Prod.fst).erase x) \
      ((old.freshNeighbors x).biUnion fun b ↦ (torusGraph L L).neighborFinset b) =
      ((old.selected.image Prod.fst).erase x) \
        ((generationOuterPositions c).toFinset.image (starTorusChart x turns)) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset,
      whiteGeneration_actual_outer hL old x c turns hArms]
    exact and_congr_right fun hv ↦ not_congr (and_iff_right (Finset.mem_erase.mp hv).1).symm
  rw [hOutside]
  exact whiteGeneration_actual_far_count hL old x hx c turns

/-- For at least 22 actual selected endpoints all with fresh input, a
root and its canonical chart realize the sixth numerical row. The bound
holds for arbitrary global selections with these hypotheses. -/
theorem whiteLarge_actual_torus_price_le (hL : 5 ≤ L) (old : Cut (torusGraph L L))
    (hCard : 22 ≤ (old.selected.image Prod.fst).card)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      generationLocalPrice c ((old.selected.image Prod.fst).card - 1)
        (whiteGeneration_actual_flags old x c turns) = some cost ∧
      cost ≤ 9684626851690 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (old.selected.image Prod.fst).card)
  obtain ⟨c,turns,cost,hProfile,hArms,_,hPrice,hBound⟩ :=
    whiteLarge_actual_torus_price_le_at hL old hCard x hx (hFresh x hx)
  exact ⟨x,hx,c,turns,cost,hProfile,hArms,hPrice,hBound⟩

end PEPSProofs.CheckerboardWhiteGeneration
