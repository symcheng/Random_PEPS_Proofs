import PEPSProofs.CheckerboardStarTorusWitnessWithHistory
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators

/-! The scalar input sum in the mixed-frontier comparison of
`fd:sec:checkersixstars` uses the smaller-depth star charges on the
actual child cuts, with the previous deletions intact. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open scoped BigOperators

/-- The largest white star price for each possible number of new edges.
The empty scalar child contributes zero. -/
private def whiteScalarPrice : ℕ → ℚ
  | 1 => starPrice false 0
  | 2 => starPrice false 2
  | 3 => starPrice false 3
  | _ => 0

private theorem starPrice_le_whiteScalarPrice (shape : Fin 4) :
    starPrice false shape ≤ whiteScalarPrice (starArity shape) := by
  fin_cases shape <;> decide +kernel

private theorem exposedWhiteSignal_eq_card_sum (i : Fin 4) :
    (∑ j ∈ Finset.range (i.val + 1), (i.val.choose j : ℚ) *
      (whiteScalarPrice j / (6 : ℚ) ^ (i.val - j))) = exposedWhiteSignal i.val := by
  fin_cases i <;> decide +kernel

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

local notation "Vₛ" => TorusVertex L L
local notation "Gₛ" => torusGraph L L

/-- The weighted scalar-child sum in a black deletion row is at most
the manuscript's exposed white signal. `error` is evaluated at the
child distance, and its star bound applies with arbitrary histories. -/
theorem starTorus_blackScalarChildSum_le (hL : 3 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (c : Cut Gₛ) (x : Vₛ) (hx : x ∈ c.selected.image Prod.fst)
    (hBlack : checkerboardSevenBlack hEven phase x = true)
    (error : Cut Gₛ → ℝ)
    (hZero : ∀ a, a.selected = ∅ → error a ≤ 0)
    (hStarPrice : ∀ a (z : Vₛ) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      error a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ)) :
    (∑ J, error (starTorusWitnessChild c x J false) / (inputDivisor c x J : ℝ)) ≤
      (exposedWhiteSignal (c.freshNeighbors x).card : ℝ) := by
  let P := @Cut.freshNeighbors Vₛ _
    (fun a b ↦ @LinearOrder.toDecidableEq Vₛ ‹LinearOrder Vₛ› a b) _ _ c x
  have hP : P = c.freshNeighbors x := by
    have hDec : @LinearOrder.toDecidableEq Vₛ ‹LinearOrder Vₛ› =
        TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
    dsimp only [P]
    rw [hDec]
  let i := P.card
  have hDegree : (Gₛ).degree x ≤ 4 := by
    change ((Gₛ).neighborFinset x).card ≤ 4
    rw [starTorus_neighborFinset hL x]
    exact Finset.card_image_le.trans (by simp)
  have hSelected : 0 < (c.profile x).1 := by
    obtain ⟨⟨_, z⟩, hz, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.card_pos.mpr ⟨z, Cut.mem_selectedAt.mpr hz⟩
  have hi : i ≤ 3 := by
    have hProfile := c.profile_fresh_sum x
    rw [← hP] at hProfile
    change _ + _ + i = _ at hProfile
    omega
  have hPrice (J : Inputs c x) :
      error (starTorusWitnessChild c x J false) ≤ (whiteScalarPrice J.val.card : ℝ) := by
    let child := starTorusWitnessChild c x J false
    have hEdges : child.selected = J.val.image (fun v ↦ (v, x)) := by
      simp [child, starTorusWitnessChild, Cut.eraseRoot]
    by_cases hEmpty : J.val = ∅
    · have hChildEmpty : child.selected = ∅ := by rw [hEdges, hEmpty, Finset.image_empty]
      simpa only [hEmpty, Finset.card_empty, whiteScalarPrice, Rat.cast_zero] using hZero child hChildEmpty
    · have hNe : child.selected.Nonempty := by
        rw [hEdges]
        exact (Finset.nonempty_iff_ne_empty.mpr hEmpty).image _
      have hParent (e : Vₛ × Vₛ) (he : e ∈ child.selected) : e.2 = x := by
        rw [hEdges] at he
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
        rfl
      have hCard : child.selected.card = J.val.card := by
        rw [hEdges, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
      have hCardLe : child.selected.card ≤ 3 := by
        rw [hCard]
        exact (Finset.card_le_card (Finset.mem_powerset.mp J.prop)).trans hi
      obtain ⟨hNeighbors, hRelax⟩ := child.relaxation_isolatedStar_of_parent x hParent hNe
      let isolated := Cut.isolatedStar x (child.selected.image Prod.fst) hNeighbors
      have hIsoEdges : isolated.selected = child.selected := hRelax.selected_eq
      obtain ⟨shape, turns, _, hShape, hArity, _⟩ := starTorus_cut_colored_classify
        hL hEven phase isolated x rfl (hIsoEdges ▸ hNe) (hIsoEdges ▸ hCardLe)
      have hBound := hStarPrice child x shape turns (hIsoEdges.symm.trans hShape)
      rw [hBlack] at hBound
      refine hBound.trans ?_
      rw [← hCard, ← hIsoEdges, hArity]
      exact_mod_cast starPrice_le_whiteScalarPrice shape
  calc
    _ ≤ ∑ J : Inputs c x, ↑(whiteScalarPrice J.val.card) / (inputDivisor c x J : ℝ) :=
      Finset.sum_le_sum fun J _ ↦ div_le_div_of_nonneg_right (hPrice J) (Nat.cast_nonneg _)
    _ = ∑ J ∈ P.powerset,
        (whiteScalarPrice J.card : ℝ) / (6 : ℝ) ^ (i - J.card) := by
      simpa only [inputDivisor, Nat.cast_pow, Nat.cast_ofNat] using
        (Finset.sum_coe_sort P.powerset fun J ↦ (whiteScalarPrice J.card : ℝ) / (6 : ℝ) ^ (i - J.card))
    _ = ∑ j ∈ Finset.range (i + 1), i.choose j •
        ((whiteScalarPrice j : ℝ) / (6 : ℝ) ^ (i - j)) :=
      Finset.sum_powerset_apply_card (fun j ↦ (whiteScalarPrice j : ℝ) / (6 : ℝ) ^ (i - j)) (x := P)
    _ = (exposedWhiteSignal i : ℝ) := by
      have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (exposedWhiteSignal_eq_card_sum ⟨i, by omega⟩)
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
        Rat.cast_ofNat, nsmul_eq_mul] using h
    _ = (exposedWhiteSignal (c.freshNeighbors x).card : ℝ) := by
      change (exposedWhiteSignal P.card : ℝ) = _
      rw [hP]

end PEPSProofs.ReadoutBorn.CheckerboardStar
