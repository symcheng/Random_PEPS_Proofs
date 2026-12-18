import PEPSProofs.CheckerboardWhiteGenerationActualFourGeometry
import PEPSProofs.CheckerboardWhiteGenerationMidOrientations

/-! The rotated canonical chart and half-plane anchor for medium-size
selections of actual torus endpoints. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar

private theorem whiteMid_rotate_mask_mem (turns : Fin 4) (mask : ℕ) (hMask : mask ∈ whiteMidMasks) :
    whiteFourRotateMask turns mask ∈ whiteMidMasks := by
  let inverse : Fin 4 := ⟨(4 - turns.val) % 4, Nat.mod_lt _ (by decide)⟩
  have hIndex (i : Fin 8) :
      (i.val + (8 - 2 * turns.val)) % 8 = (whiteMidSymmetryIndex inverse false i).val := by
    change (i.val + (8 - 2 * turns.val)) % 8 = (i.val + 2 * ((4 - turns.val) % 4)) % 8
    have hTurns := turns.isLt
    omega
  have hMaskEq : whiteFourRotateMask turns mask = whiteMidOrientMask inverse false mask := by
    unfold whiteFourRotateMask whiteMidOrientMask
    congr 1
    apply Finset.filter_congr
    intro i _
    change mask.testBit ((i.val + (8 - 2 * turns.val)) % 8) = true ↔
      mask.testBit (whiteMidSymmetryIndex inverse false i).val = true
    rw [hIndex]
  rw [hMaskEq]
  exact whiteMid_orient_mask_mem inverse false mask hMask

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- A finite selection of at most 21 actual endpoints with fresh input
has a canonical chart whose selected king neighbors lie in a half-plane.
The lift stays in a radius-40 box and is closed under selected king steps.
The next step fits in a radius-42 box, where the torus projection is
injective when `84 < L`, covering the manuscript's `100 ≤ L` range. -/
theorem whiteMid_actual_torus_layout (hL : 84 < L) (old : Cut (torusGraph L L))
    (hNe : (old.selected.image Prod.fst).Nonempty)
    (hHigh : (old.selected.image Prod.fst).card ≤ 21)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      whiteFourRotateMask turns (whiteFourTorusMaskAt (old.selected.image Prod.fst) x) ∈ whiteMidMasks := by
  obtain ⟨x,hx,hMask⟩ := whiteMid_choose_torus_anchor hL (old.selected.image Prod.fst) hNe hHigh
  obtain ⟨c,turns,hProfile,hArms⟩ := whiteGeneration_actual_case (by omega) old x hx (hFresh x hx)
  exact ⟨x,hx,c,turns,hProfile,hArms,whiteMid_rotate_mask_mem turns _ hMask⟩

end PEPSProofs.CheckerboardWhiteGeneration
