import PEPSProofs.CheckerboardStarMixedPrice
import PEPSProofs.CheckerboardStarMixedScalar
import PEPSProofs.CheckerboardStarWhiteDetachedPrice

/-! The black mixed row and both detached rows of `fd:sec:checkersixstars`
on the actual torus cut, with child errors at the preceding distance. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open scoped BigOperators

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [torusAdj : DecidableRel (torusGraph L L).Adj]

local notation "Vₛ" => TorusVertex L L
local notation "Gₛ" => torusGraph L L

private theorem torusDegree_eq_four (hL : 3 ≤ L) (hEven : 2 ∣ L) (y : Vₛ) : (Gₛ).degree y = 4 := by
  change ((Gₛ).neighborFinset y).card = 4
  rw [starTorus_neighborFinset hL y]
  have hInj : Function.Injective (fun i ↦ torusOffset y (starSpoke i)) := by
    intro i j he
    exact starSpoke_injective (starTorusChart_injOn (r := 1) (by omega) y 0
      (starSpoke_inOffsetBox i) (starSpoke_inOffsetBox j) he)
  rw [Finset.card_image_of_injective _ hInj]
  decide +kernel

variable [LinearOrder (TorusVertex L L)]

local notation "orderDec" => (@LinearOrder.toDecidableEq Vₛ ‹LinearOrder Vₛ›)

omit [NeZero L] [Fact (1 < L)] [DecidableRel (Gₛ).Adj] in
private theorem orderDec_eq : orderDec = TNLean.PEPS.instDecidableEqTorusVertex L L :=
  Subsingleton.elim _ _

omit [DecidableRel (Gₛ).Adj] in
private theorem selected_image_order (c : Cut Gₛ) (x : Vₛ) (hx : x ∈ c.selected.image Prod.fst) :
    x ∈ @Finset.image (Vₛ × Vₛ) Vₛ orderDec Prod.fst c.selected := by
  rwa [orderDec_eq]

private theorem freshNeighbors_order_eq (c : Cut Gₛ) (x : Vₛ) :
    @Cut.freshNeighbors Vₛ _ orderDec _ _ c x = c.freshNeighbors x := by rw [orderDec_eq]

private theorem generalStopPrice_order_eq (a : Cut Gₛ) (black : Vₛ → Bool) :
    @generalStopPrice Vₛ _ orderDec _ _ a black =
      @generalStopPrice Vₛ _ (TNLean.PEPS.instDecidableEqTorusVertex L L) _ _ a black := by
  rw [orderDec_eq]

private theorem matrixChildStopPrice_eq (c : Cut Gₛ) (x : Vₛ) (J : Finset Vₛ)
    (dec : DecidableEq Vₛ) (hJ : J ⊆ @Cut.freshNeighbors Vₛ _ dec _ _ c x)
    (K : Inputs c x) (hEq : J = K.val) (black : Vₛ → Bool) :
    @generalStopPrice Vₛ _ dec _ _ (@Cut.eraseRoot Vₛ _ dec _ _ c x J hJ true) black =
      @generalStopPrice Vₛ _ (TNLean.PEPS.instDecidableEqTorusVertex L L) _ _
        (starTorusWitnessChild c x K true) black := by
  have hDec : dec = TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  subst dec
  subst J
  unfold starTorusWitnessChild
  rfl

set_option maxHeartbeats 800000 in
/-- At a selected black root with fresh legs, the discounted mixed
deletion costs at most the general stop price on the original cut.
The child stopping bounds apply to the errors one distance step earlier,
with their deletion histories retained. -/
theorem starTorus_blackMixedDiscountedDeletionCharge_le (hL : 3 ≤ L) (hEven : 2 ∣ L)
    (phase : ZMod 2) (c : Cut Gₛ) (x : Vₛ)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (hx : x ∈ c.selected.image Prod.fst) (hBlack : checkerboardSevenBlack hEven phase x = true)
    (hFresh : (c.freshNeighbors x).Nonempty) (error : ℕ → Cut Gₛ → ℝ) (k : ℕ)
    (hNonneg : ∀ a, 0 ≤ error k a)
    (hMatrix : ∀ J : Inputs c x, error k (starTorusWitnessChild c x J true) ≤
      (generalStopPrice (starTorusWitnessChild c x J true) (checkerboardSevenBlack hEven phase) : ℝ))
    (hZero : ∀ a, a.selected = ∅ → error k a ≤ 0)
    (hStarPrice : ∀ a (z : Vₛ) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      error k a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ)) :
    discountedDeletionCharge c (checkerboardSevenBlack hEven phase) x .mixed
      (fun J ↦ error k (starTorusWitnessChild c x J true))
      (fun J ↦ error k (starTorusWitnessChild c x J false)) ≤
      (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  let black := checkerboardSevenBlack hEven phase
  have hDegree := torusDegree_eq_four hL hEven
  have hFreshOrder : (@Cut.freshNeighbors Vₛ _ orderDec _ _ c x).Nonempty := by
    rwa [freshNeighbors_order_eq]
  have hSignal : (∑ J, error k (starTorusWitnessChild c x J false) / (inputDivisor c x J : ℝ)) ≤
      (exposedWhiteSignal (@Cut.freshNeighbors Vₛ _ orderDec _ _ c x).card : ℝ) :=
    (starTorus_blackScalarChildSum_le hL hEven phase c x hx hBlack (error k) hZero hStarPrice).trans_eq
      (congrArg (fun fresh : Finset Vₛ ↦ (exposedWhiteSignal fresh.card : ℝ))
        (freshNeighbors_order_eq c x).symm)
  have hCharge := @blackMixedDiscountedDeletionCharge_le Vₛ _ ‹LinearOrder Vₛ› Gₛ torusAdj
    c black x hStar (selected_image_order c x hx) hBlack
    (fun {_ _} h ↦ checkerboardSevenBlack_adj hEven phase h) (fun y ↦ (hDegree y).le) (hDegree x) hFreshOrder
    (fun J ↦ error k (starTorusWitnessChild c x J true)) (fun J ↦ error k (starTorusWitnessChild c x J false))
    (fun _ ↦ hNonneg _) (fun _ ↦ hNonneg _)
    (fun J ↦ by
      have hJ := Finset.mem_powerset.mp J.prop
      refine (hMatrix J).trans_eq ?_
      apply congrArg (fun q : ℚ ↦ (q : ℝ))
      symm
      with_reducible exact matrixChildStopPrice_eq c x J.val orderDec hJ J rfl black)
    (by with_reducible exact hSignal)
  exact hCharge.trans_eq (congrArg (fun q : ℚ ↦ (q : ℝ)) (generalStopPrice_order_eq c black))

set_option maxHeartbeats 800000 in
/-- At a selected black root with no fresh legs, the sole matrix
child pays for the detached deletion at the preceding distance. -/
theorem starTorus_blackDetachedDiscountedDeletionCharge_le (hL : 3 ≤ L) (hEven : 2 ∣ L)
    (phase : ZMod 2) (c : Cut Gₛ) (x : Vₛ)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (hx : x ∈ c.selected.image Prod.fst) (hBlack : checkerboardSevenBlack hEven phase x = true)
    (hFresh : c.freshNeighbors x = ∅) (error : ℕ → Cut Gₛ → ℝ) (k : ℕ)
    (hNonneg : ∀ a, 0 ≤ error k a)
    (hMatrix : ∀ J : Inputs c x, error k (starTorusWitnessChild c x J true) ≤
      (generalStopPrice (starTorusWitnessChild c x J true) (checkerboardSevenBlack hEven phase) : ℝ)) :
    discountedDeletionCharge c (checkerboardSevenBlack hEven phase) x .detached
      (fun J ↦ error k (starTorusWitnessChild c x J true))
      (fun J ↦ error k (starTorusWitnessChild c x J false)) ≤
      (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  let black := checkerboardSevenBlack hEven phase
  have hDegree := torusDegree_eq_four hL hEven
  have hFreshOrder : @Cut.freshNeighbors Vₛ _ orderDec _ _ c x = ∅ := by
    rwa [freshNeighbors_order_eq]
  have hCharge := @blackDetachedDiscountedDeletionCharge_le Vₛ _ ‹LinearOrder Vₛ› Gₛ torusAdj
    c black x hStar (selected_image_order c x hx) hBlack
    (fun {_ _} h ↦ checkerboardSevenBlack_adj hEven phase h) (fun y ↦ (hDegree y).le) (hDegree x) hFreshOrder
    (fun J ↦ error k (starTorusWitnessChild c x J true)) (fun J ↦ error k (starTorusWitnessChild c x J false))
    (fun _ ↦ hNonneg _) (fun J ↦ by
      have hJ := Finset.mem_powerset.mp J.prop
      refine (hMatrix J).trans_eq ?_
      apply congrArg (fun q : ℚ ↦ (q : ℝ))
      symm
      with_reducible exact matrixChildStopPrice_eq c x J.val orderDec hJ J rfl black)
  exact hCharge.trans_eq (congrArg (fun q : ℚ ↦ (q : ℝ)) (generalStopPrice_order_eq c black))

set_option maxHeartbeats 800000 in
/-- All-white selections with a detached root only need the previous
general stop bound. The matrix child keeps the actual deletion history. -/
theorem starTorus_whiteDetachedDiscountedDeletionCharge_le (hL : 3 ≤ L) (hEven : 2 ∣ L)
    (phase : ZMod 2) (c : Cut Gₛ) (x : Vₛ)
    (hWhite : c.blackSelected (checkerboardSevenBlack hEven phase) = ∅)
    (hx : x ∈ c.selected.image Prod.fst) (hFresh : c.freshNeighbors x = ∅)
    (error : ℕ → Cut Gₛ → ℝ) (k : ℕ)
    (hGeneral : ∀ a, a.BlackStar (checkerboardSevenBlack hEven phase) →
      error k a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ)) :
    discountedDeletionCharge c (checkerboardSevenBlack hEven phase) x .detached
      (fun J ↦ error k (starTorusWitnessChild c x J true))
      (fun J ↦ error k (starTorusWitnessChild c x J false)) ≤
      (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  let black := checkerboardSevenBlack hEven phase
  have hDegree := torusDegree_eq_four hL hEven x
  have hSelected : 0 < (c.selectedAt x).card := by
    obtain ⟨⟨y,z⟩,he,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.card_pos.mpr ⟨z,Cut.mem_selectedAt.mpr he⟩
  have hMatrix (J : Inputs c x) : error k (starTorusWitnessChild c x J true) ≤
      (generalStopPrice (starTorusWitnessChild c x J true) black : ℝ) := by
    apply hGeneral
    unfold starTorusWitnessChild
    exact c.blackStar_eraseRoot black (c.blackStar_of_blackSelected_empty black hWhite)
      (fun {_ _} ↦ checkerboardSevenBlack_adj hEven phase) x hSelected hDegree.le
      (by simp [black, hWhite]) _ _ _
  have hFreshOrder : @Cut.freshNeighbors Vₛ _ orderDec _ _ c x = ∅ := by
    rwa [freshNeighbors_order_eq]
  have hCharge := @whiteDetachedDiscountedDeletionCharge_le Vₛ _ ‹LinearOrder Vₛ› Gₛ torusAdj
    c black x hWhite (selected_image_order c x hx) hDegree hFreshOrder
    (fun J ↦ error k (starTorusWitnessChild c x J true)) (fun J ↦ error k (starTorusWitnessChild c x J false))
    (fun J ↦ by
      have hJ := Finset.mem_powerset.mp J.prop
      refine (hMatrix J).trans_eq ?_
      apply congrArg (fun q : ℚ ↦ (q : ℝ))
      symm
      with_reducible exact matrixChildStopPrice_eq c x J.val orderDec hJ J rfl black)
  exact hCharge.trans_eq (congrArg (fun q : ℚ ↦ (q : ℝ)) (generalStopPrice_order_eq c black))

end PEPSProofs.ReadoutBorn.CheckerboardStar
