import PEPSProofs.CheckerboardStarActualStep
import PEPSProofs.CheckerboardStarBlackInduction
import PEPSProofs.CheckerboardStarTorusWitnessWithHistory
import PEPSProofs.CheckerboardWhiteGenerationActualRows

/-! Simultaneous distance induction in `fd:sec:checkersixstars`. The inputs
still required from the physical estimates and the eight finite trees are
explicit. The induction uses the actual child cut at every deletion. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open PEPSProofs.CheckerboardWhiteGeneration

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

local notation "Vₛ" => TorusVertex L L
local notation "Gₛ" => torusGraph L L

/-- Both bounds at one distance, with arbitrary prior deletions. -/
def starTorusDistanceBounds (black : Vₛ → Bool) (error : ℕ → Cut Gₛ → ℝ) (d : ℕ) : Prop :=
  (∀ a : Cut Gₛ, a.BlackStar black → error d a ≤ (generalStopPrice a black : ℝ)) ∧
  (∀ (a : Cut Gₛ) (z : Vₛ) (shape turns : Fin 4),
    a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
    error d a ≤ (starPrice (!(black z)) shape : ℝ))

/-- The remaining all-white comparison, before applying any of the six
numerical bounds. This must follow from the arm sums and local estimates
for the chosen chart, using only smaller distances for the terminals. -/
def starTorusWhiteComparison (black : Vₛ → Bool) (error : ℕ → Cut Gₛ → ℝ) : Prop :=
  ∀ d, 10 < d → (∀ j < d, starTorusDistanceBounds black error j) →
    ∀ (a : Cut Gₛ), a.blackSelected black = ∅ →
      (∀ y ∈ a.selected.image Prod.fst, (a.freshNeighbors y).Nonempty) →
      ∀ x ∈ a.selected.image Prod.fst, ∀ (c : Fin 8) (turns : Fin 4) (cost : ℕ),
        (activeCase c).1 = a.profile x →
        a.freshNeighbors x = (activeCase c).2.toFinset.image (starTorusChart x turns) →
        generationCutPrice c ((a.selected.image Prod.fst).card - 1)
          (whiteGeneration_actual_flags a x c turns) cost →
        (99999 / 100000 : ℝ) ^ 4 * error d a ≤
          ((cost : ℝ) / 10 ^ 13) * (generalStopPrice a black : ℝ)

set_option maxHeartbeats 1200000 in
/-- Both terminal estimates hold at every distance given the starting prices,
the one-site steps, the all-white comparison and the eight witnesses. -/
theorem starTorus_distance_induction (hL : 84 < L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (error : ℕ → Cut Gₛ → ℝ)
    (hNonneg : ∀ k a, 0 ≤ error k a)
    (hZero : ∀ k, ∀ a : Cut Gₛ, a.selected = ∅ → error k a ≤ 0)
    (hStart : ∀ k ≤ 10, starTorusDistanceBounds (checkerboardSevenBlack hEven phase) error k)
    (hStep : ∀ (k : ℕ) (a : Cut Gₛ) (y : Vₛ) (kind : PlanarDeletionKind),
      y ∈ a.selected.image Prod.fst →
      (match kind with
       | .detached => a.freshNeighbors y = ∅
       | .signed => (a.freshNeighbors y).Nonempty ∧ spectators a y = ∅
       | .mixed => (a.freshNeighbors y).Nonempty) →
      error (k + 1) a ≤ discountedDeletionCharge a (checkerboardSevenBlack hEven phase) y kind
        (fun K ↦ error k (starTorusWitnessChild a y K true))
        (fun K ↦ error k (starTorusWitnessChild a y K false)))
    (hWhite : starTorusWhiteComparison (checkerboardSevenBlack hEven phase) error)
    (hWitness : ∀ b s, Nonempty (IsolatedStarWitness b s)) (distance : ℕ) :
    starTorusDistanceBounds (checkerboardSevenBlack hEven phase) error distance := by
  induction distance using Nat.strong_induction_on with
  | h d ih =>
    by_cases hSmall : d ≤ 10
    · exact hStart d hSmall
    have hLarge : 10 < d := by omega
    let black := checkerboardSevenBlack hEven phase
    constructor
    · intro a hStar
      obtain _ | k := d
      · omega
      have hPrev := ih k (by omega)
      by_cases hb : (a.blackSelected black).Nonempty
      · exact starTorus_blackGeneralStop_succ (by omega) hEven phase error k
          (hNonneg k) (hZero k) hPrev.1 hPrev.2 (hStep k) a hStar hb
      have hw := Finset.not_nonempty_iff_eq_empty.mp hb
      by_cases he : a.selected = ∅
      · rw [generalStopPrice, ite_eq_left he, Rat.cast_zero]
        exact hZero _ a he
      by_cases hf : ∀ x ∈ a.selected.image Prod.fst, (a.freshNeighbors x).Nonempty
      · have hNe := (Finset.nonempty_iff_ne_empty.mpr he).image Prod.fst
        obtain ⟨x,hx,c,turns,cost,hProfile,hArms,hPrice,hCost⟩ :=
          whiteGeneration_actual_torus_price_le hL a hNe hf
        have hCmp := hWhite (k+1) hLarge ih a hw hf x hx c turns cost hProfile hArms hPrice
        obtain ⟨hRate,hDiscount⟩ := generationRowCap_discount hCost (steps := 4) le_rfl
        have hStop : 0 ≤ (generalStopPrice a black : ℝ) := (hNonneg k a).trans (hPrev.1 a hStar)
        exact le_of_mul_le_mul_left
          (hCmp.trans (mul_le_mul_of_nonneg_right (hRate.trans hDiscount) hStop)) (by norm_num)
      · push Not at hf
        obtain ⟨x,hx,hxEmpty⟩ := hf
        have hDetached : a.freshNeighbors x = ∅ := by simpa using hxEmpty
        exact (hStep k a x .detached hx hDetached).trans
          (starTorus_whiteDetachedDiscountedDeletionCharge_le (by omega) hEven phase a x
            hw hx hDetached error k hPrev.1)
    · intro a z shape turns ha
      obtain ⟨w⟩ := hWitness (black z) shape
      exact (starTorus_checkedShapeWithHistory_actual_bound (by omega) hEven phase z a shape turns ha
        error d hNonneg (fun j _ ↦ hZero j) (fun j hj ↦ (ih j hj).1) (fun j hj ↦ (ih j hj).2)
        hStep w (w.horizon.trans hLarge.le)).le

set_option maxHeartbeats 1000000 in
/-- Remove the distance normalization on every admissible actual cut.
The one-site inequality is used only in the common region. -/
theorem starTorus_margin_decay (hL : 84 < L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (region : Finset Vₛ) (raw : Cut Gₛ → ℝ) (hNonneg : ∀ c, 0 ≤ raw c)
    (hZero : ∀ c : Cut Gₛ, c.selected = ∅ → raw c ≤ 0)
    (hHaar : ∀ k ≤ 10, ∀ c : Cut Gₛ, c.selected.Nonempty → c.FrontierWithin region k →
      raw c ≤ startingHaarBound c (checkerboardSevenBlack hEven phase))
    (hLocal : ∀ (c : Cut Gₛ) (x : Vₛ) (kind : PlanarDeletionKind),
      x ∈ c.selected.image Prod.fst → x ∈ region → c.freshNeighbors x ⊆ region →
      (∀ e ∈ c.selected, e.1 ∈ region) →
      (match kind with
       | .detached => c.freshNeighbors x = ∅
       | .signed => (c.freshNeighbors x).Nonempty ∧ spectators c x = ∅
       | .mixed => (c.freshNeighbors x).Nonempty) →
      raw c ≤ (99999 / 100000 : ℝ) * discountedDeletionCharge c (checkerboardSevenBlack hEven phase) x kind
        (fun J ↦ raw (starTorusWitnessChild c x J true))
        (fun J ↦ raw (starTorusWitnessChild c x J false)))
    (hWhite : starTorusWhiteComparison (checkerboardSevenBlack hEven phase)
      (checkerboardMarginNormalizedError region 512 raw))
    (hWitness : ∀ b s, Nonempty (IsolatedStarWitness b s))
    (d : ℕ) (c : Cut Gₛ) (hMargin : c.FrontierWithin region d)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase)) :
    raw c ≤ 512 * (99999 / 100000 : ℝ) ^ d *
      (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  let error := checkerboardMarginNormalizedError region 512 raw
  have hEmpty (j : ℕ) (a : Cut Gₛ) (ha : a.selected = ∅) : error j a ≤ 0 := by
    unfold error checkerboardMarginNormalizedError
    split
    · exact div_nonpos_of_nonpos_of_nonneg (hZero a ha) (by positivity)
    · exact le_rfl
  obtain ⟨hStart,hStarStart⟩ :=
    starTorus_marginNormalizedStartingPrices (by omega) hEven phase region raw hZero hHaar
  have hBounds := starTorus_distance_induction hL hEven phase error
    (fun j a ↦ checkerboardMarginNormalizedError_nonneg region 512 (by norm_num) raw j a (hNonneg a))
    hEmpty (fun j hj ↦ ⟨hStart j hj, hStarStart j hj⟩)
    (starTorus_normalized_step_of_local (by omega) region 512 (by norm_num)
      (checkerboardSevenBlack hEven phase) raw hNonneg hLocal)
    hWhite hWitness d
  have hBound := hBounds.1 c hStar
  rw [show error d c = _ from checkerboardMarginNormalizedError_of_margin region 512 raw d c hMargin] at hBound
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hBound

end PEPSProofs.ReadoutBorn.CheckerboardStar
