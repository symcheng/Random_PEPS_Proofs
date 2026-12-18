import PEPSProofs.CheckerboardWhiteGenerationActualLayout
import PEPSProofs.CheckerboardWhiteGenerationFourTorus

/-! The rotated canonical chart and certified anchor of a four-site
selection in the actual torus cut. -/

namespace PEPSProofs.CheckerboardWhiteGeneration

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.ReadoutBorn.CheckerboardStar
open scoped BigOperators

/-- The mask indices run clockwise, while the chart turns counterclockwise. -/
private def whiteFourRotatedIndex (turns : Fin 4) (i : Fin 8) : Fin 8 :=
  ⟨(i.val + (8 - 2 * turns.val)) % 8, Nat.mod_lt _ (by decide)⟩

private theorem whiteFourRotatedIndex_offset (turns : Fin 4) (i : Fin 8) :
    whiteFourKingOffset (whiteFourRotatedIndex turns i) = starQuarterTurn turns (whiteFourKingOffset i) := by
  fin_cases turns <;> fin_cases i <;> decide +kernel

/-- Read a full king mask in the canonical chart of a quarter-turned cut. -/
def whiteFourRotateMask (turns : Fin 4) (mask : ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin 8)).filter (fun i ↦ mask.testBit (whiteFourRotatedIndex turns i).val),
    2 ^ i.val

/-- The certified fourth-row masks are closed under quarter turns. -/
theorem whiteFour_rotate_mask_mem (turns : Fin 4) (mask : ℕ) (hMask : mask ∈ whiteFourMasks) :
    whiteFourRotateMask turns mask ∈ whiteFourMasks := by
  have check : whiteFourMasks.all (fun m ↦ decide (whiteFourRotateMask turns m ∈ whiteFourMasks)) = true := by
    fin_cases turns <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check mask hMask)

private def whiteFourRotateSite {L : ℕ} (x : TorusVertex L L) (turns : Fin 4)
    (y : TorusVertex L L) : TorusVertex L L :=
  let z := y - x
  x + (![z,(-z.2,z.1),(-z.1,-z.2),(z.2,-z.1)] turns : TorusVertex L L)

private theorem whiteFourRotateSite_offset {L : ℕ} (x : TorusVertex L L) (turns : Fin 4)
    (p : ℤ × ℤ) : whiteFourRotateSite x turns (torusOffset x p) = starTorusChart x turns p := by
  rcases x with ⟨a,b⟩
  rcases p with ⟨u,v⟩
  fin_cases turns <;> apply Prod.ext <;>
    simp [whiteFourRotateSite, torusOffset, starTorusChart, starQuarterTurn]

private def whiteFourPullback {L : ℕ} [NeZero L] (pts : Finset (TorusVertex L L))
    (x : TorusVertex L L) (turns : Fin 4) : Finset (TorusVertex L L) :=
  Finset.univ.filter fun y ↦ whiteFourRotateSite x turns y ∈ pts

private theorem whiteFour_torus_pullback_mask {L : ℕ} [NeZero L]
    (pts : Finset (TorusVertex L L)) (x : TorusVertex L L) (turns : Fin 4) :
    whiteFourTorusMaskAt (whiteFourPullback pts x turns) x =
      whiteFourRotateMask turns (whiteFourTorusMaskAt pts x) := by
  unfold whiteFourTorusMaskAt whiteFourRotateMask
  congr 1
  ext i
  trans whiteFourRotatedIndex turns i ∈ whiteFourTorusDirections pts x
  · simp only [whiteFourTorusDirections, Finset.mem_filter, Finset.mem_univ, true_and, whiteFourPullback,
      whiteFourRotatedIndex_offset, whiteFourRotateSite_offset, starTorusChart]
  · exact (whiteFour_testBit_mask _ _).symm.trans (by simp only [Finset.mem_filter, Finset.mem_univ, true_and])

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

/-- The local selected flags in the chart are obtained by restricting
the rotated full king mask of the actual endpoints. -/
theorem whiteFour_actual_flags_project (old : Cut (torusGraph L L)) (x : TorusVertex L L)
    (c : Fin 8) (turns : Fin 4) :
    (whiteGeneration_actual_flags old x c turns).map (· == 1) =
      whiteFourVisible c (whiteFourRotateMask turns (whiteFourTorusMaskAt (old.selected.image Prod.fst) x)) := by
  let pts := old.selected.image Prod.fst
  rw [← whiteFour_torus_pullback_mask pts x turns]
  apply whiteFour_flags_project (whiteFourPullback pts x turns) x c _ (whiteGeneration_actual_flags_length old x c turns)
  intro pf hpf
  simpa only [whiteFourPullback, Finset.mem_filter, Finset.mem_univ, true_and, whiteFourRotateSite_offset, pts]
    using (whiteGeneration_actual_flags_spec old x c turns pf hpf).1

variable [DecidableRel (torusGraph L L).Adj]

/-- One of four selected endpoints with fresh input has a canonical chart
whose full king mask belongs to the certified fourth-row family. -/
theorem whiteFour_actual_torus_layout (hL : 12 < L) (old : Cut (torusGraph L L))
    (hCard : (old.selected.image Prod.fst).card = 4)
    (hFresh : ∀ x ∈ old.selected.image Prod.fst, (old.freshNeighbors x).Nonempty) :
    ∃ x ∈ old.selected.image Prod.fst, ∃ (c : Fin 8) (turns : Fin 4),
      (activeCase c).1 = old.profile x ∧
      old.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) ∧
      whiteFourRotateMask turns (whiteFourTorusMaskAt (old.selected.image Prod.fst) x) ∈ whiteFourMasks := by
  obtain ⟨x,hx,hMask⟩ := whiteFour_choose_torus_anchor hL (old.selected.image Prod.fst) hCard
  obtain ⟨c,turns,hProfile,hArms⟩ := whiteGeneration_actual_case (by omega) old x hx (hFresh x hx)
  exact ⟨x,hx,c,turns,hProfile,hArms,whiteFour_rotate_mask_mem turns _ hMask⟩

end PEPSProofs.CheckerboardWhiteGeneration
