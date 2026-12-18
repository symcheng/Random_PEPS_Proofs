import PEPSProofs.CheckerboardWhiteGenerationActualSmallRows
import PEPSProofs.CheckerboardWhiteGenerationActualTripleRow
import PEPSProofs.CheckerboardWhiteGenerationActualFourRow
import PEPSProofs.CheckerboardWhiteGenerationActualMidRow
import PEPSProofs.CheckerboardWhiteGenerationActualLargeRow

/-! The six grid bounds in Proposition `fd:prop:checkerwhitegeneration`.
These are bounds on the certificate evaluated on the original cut. Applying
them to the physical error also requires the local tariffs and the conversion
of the actual arm sums to the certificate's matrix and scalar expressions. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

/-- Exact upper bounds in units of the certificate grid, classified by
the total number of selected sites, including the root. -/
def generationRowCap (m : ℕ) : ℕ :=
  if m ≤ 1 then 2303816725416 else if m = 2 then 5504268740474 else
  if m = 3 then 5530288815632 else if m = 4 then 9719839789916 else
  if m ≤ 21 then 9973808608969 else 9684626851690

/-- All six rows pay the distance discount for up to four updates. -/
theorem generationRowCap_discount {m cost steps : ℕ} (hCost : cost ≤ generationRowCap m)
    (hSteps : steps ≤ 4) :
    (cost : ℝ) / 10 ^ 13 ≤ 9999 / 10000 ∧
      (9999 / 10000 : ℝ) ≤ (99999 / 100000 : ℝ) ^ steps := by
  have hMax : generationRowCap m ≤ 9973808608969 := by
    unfold generationRowCap
    split_ifs <;> decide
  have hBound : (cost : ℝ) ≤ 9973808608969 := by exact_mod_cast hCost.trans hMax
  constructor
  · linarith
  · exact (show (9999 / 10000 : ℝ) ≤ (99999 / 100000 : ℝ) ^ (4 : ℕ) by norm_num).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hSteps)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- For every nonempty selection with surviving inputs, one actual selected
root, with its actual rotated flags, realizes the row for the size of the cut.
The old spectator count includes sites beyond the chart even on winding cuts. -/
theorem whiteGeneration_actual_torus_price_le (hL : 84 < L) (old : Cut (torusGraph L L))
    (hNe : (old.selected.image Prod.fst).Nonempty)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      generationCutPrice c ((old.selected.image Prod.fst).card - 1)
        (whiteGeneration_actual_flags old x c turns) cost ∧
      cost ≤ generationRowCap (old.selected.image Prod.fst).card := by
  have hPos := Finset.card_pos.mpr hNe
  by_cases h₁ : (old.selected.image Prod.fst).card = 1
  · rw [h₁]
    exact whiteIsolated_actual_torus_price_le (by omega) old h₁ hFresh
  by_cases h₂ : (old.selected.image Prod.fst).card = 2
  · rw [h₂]
    exact whitePair_actual_torus_price_le (by omega) old h₂ hFresh
  by_cases h₃ : (old.selected.image Prod.fst).card = 3
  · rw [h₃]
    exact whiteTriple_actual_torus_price_le (by omega) old h₃ hFresh
  by_cases h₄ : (old.selected.image Prod.fst).card = 4
  · rw [h₄]
    exact whiteFour_actual_torus_price_le (by omega) old h₄ hFresh
  have hMany : ¬ (old.selected.image Prod.fst).card ≤ 1 := by omega
  have hOld : (old.selected.image Prod.fst).card - 1 ≠ 0 := by omega
  simp only [generationCutPrice, ite_eq_right hOld, generationRowCap, ite_eq_right hMany,
    ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]
  by_cases hMid : (old.selected.image Prod.fst).card ≤ 21
  · rw [ite_eq_left hMid]
    exact whiteMid_actual_torus_price_le hL old (by omega) hMid hFresh
  · rw [ite_eq_right hMid]
    exact whiteLarge_actual_torus_price_le (by omega) old (by omega) hFresh

end PEPSProofs.CheckerboardWhiteGeneration
