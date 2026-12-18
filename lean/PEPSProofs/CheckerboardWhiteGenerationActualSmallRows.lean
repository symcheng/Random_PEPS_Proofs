import PEPSProofs.CheckerboardWhiteGenerationActualLayout
import PEPSProofs.CheckerboardWhiteGenerationPairTheorem

/-! The first two rows of the white generation certificate on actual cuts.
The singleton uses the centered final arm and has no surviving spectators. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

/-- At zero old spectators, the word must agree with every deletion bit
of the isolated calculation. Positive spectator counts use the ordinary
three-state flags, including the contributions outside the local chart. -/
def generationCutPrice (c : Fin 8) (oldCount : ℕ) (flags : List ℕ) (cost : ℕ) : Prop :=
  if oldCount = 0 then
    ∃ mask : ℕ, mask < 2 ^ (generationOuterPositions c).length ∧
      (List.range (generationOuterPositions c).length).map
        (fun j ↦ if mask.testBit j then 2 else 0) = flags ∧
      generationIsolatedPrice c mask = some cost
  else generationLocalPrice c oldCount flags = some cost

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- Selected outer sites are distinct from the selected root. -/
theorem whiteGeneration_actual_count_le (hL : 5 ≤ L) (old : Cut (torusGraph L L))
    (x : TorusVertex L L) (hx : x ∈ old.selected.image Prod.fst) (c : Fin 8) (turns : Fin 4)
    (hArms : old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns)) :
    (whiteGeneration_actual_flags old x c turns).count 1 ≤ (old.selected.image Prod.fst).card - 1 := by
  rw [whiteGeneration_actual_selected_count hL old x c turns, ← Finset.card_erase_of_mem hx]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hs,ho⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_erase.mpr ⟨((whiteGeneration_actual_outer hL old x c turns hArms v).mp ho).1,hs⟩

/-- The selected root is the only selected endpoint. Each deletion bit
in the centered singleton price comes from its actual outer chart. -/
theorem whiteIsolated_actual_torus_price_le (hL : 5 ≤ L) (old : Cut (torusGraph L L))
    (hCard : (old.selected.image Prod.fst).card = 1)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      generationCutPrice c 0 (whiteGeneration_actual_flags old x c turns) cost ∧
      cost ≤ 2303816725416 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (old.selected.image Prod.fst).card)
  obtain ⟨c,turns,hProfile,hArms⟩ := whiteGeneration_actual_case (by omega) old x hx (hFresh x hx)
  have hCount := whiteGeneration_actual_count_le hL old x hx c turns hArms
  rw [hCard] at hCount
  obtain ⟨mask,hMask,hWord⟩ := whiteIsolated_has_encoded_layout _
    (whiteGeneration_actual_flags_le old x c turns) (by omega)
  rw [whiteGeneration_actual_flags_length old x c turns] at hMask hWord
  obtain ⟨cost,hPrice,hBound⟩ := isolated_white_generation_certificate c mask hMask
  exact ⟨x,hx,c,turns,cost,hProfile,hArms,⟨mask,hMask,hWord,hPrice⟩,hBound⟩

/-- The second selected endpoint may lie outside the visible chart. -/
theorem whitePair_actual_torus_price_le (hL : 5 ≤ L) (old : Cut (torusGraph L L))
    (hCard : (old.selected.image Prod.fst).card = 2)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      generationLocalPrice c 1 (whiteGeneration_actual_flags old x c turns) = some cost ∧
      cost ≤ 5504268740474 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (old.selected.image Prod.fst).card)
  obtain ⟨c,turns,hProfile,hArms⟩ := whiteGeneration_actual_case (by omega) old x hx (hFresh x hx)
  have hCount := whiteGeneration_actual_count_le hL old x hx c turns hArms
  rw [hCard] at hCount
  obtain ⟨cost,hPrice,hBound⟩ := whitePair_all_prices_le c _
    (whiteGeneration_actual_flags_length old x c turns)
    (whiteGeneration_actual_flags_le old x c turns) hCount
  exact ⟨x,hx,c,turns,cost,hProfile,hArms,hPrice,hBound⟩

end PEPSProofs.CheckerboardWhiteGeneration
