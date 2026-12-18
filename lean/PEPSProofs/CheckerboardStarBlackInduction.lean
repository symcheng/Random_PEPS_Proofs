import PEPSProofs.CheckerboardStarTorusMixedPrice

/-! The black-priority case of the distance induction. Both branches
use the true child cuts at the previous distance. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

local notation "Vₛ" => TorusVertex L L
local notation "Gₛ" => torusGraph L L

/-- With at least one selected black endpoint, the two black deletion
rows propagate the general stop price by one distance step. The
smaller-depth star estimates apply to cuts with arbitrary histories. -/
theorem starTorus_blackGeneralStop_succ (hL : 3 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (error : ℕ → Cut Gₛ → ℝ) (k : ℕ)
    (hNonneg : ∀ a, 0 ≤ error k a)
    (hZero : ∀ a, a.selected = ∅ → error k a ≤ 0)
    (hGeneral : ∀ a, a.BlackStar (checkerboardSevenBlack hEven phase) →
      error k a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hStarPrice : ∀ a (z : Vₛ) (shape turns : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z turns) →
      error k a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (hStep : ∀ (a : Cut Gₛ) (x : Vₛ) (kind : PlanarDeletionKind),
      x ∈ a.selected.image Prod.fst →
      (match kind with
       | .detached => a.freshNeighbors x = ∅
       | .signed => (a.freshNeighbors x).Nonempty ∧ spectators a x = ∅
       | .mixed => (a.freshNeighbors x).Nonempty) →
      error (k + 1) a ≤ discountedDeletionCharge a (checkerboardSevenBlack hEven phase) x kind
        (fun J ↦ error k (starTorusWitnessChild a x J true))
        (fun J ↦ error k (starTorusWitnessChild a x J false)))
    (c : Cut Gₛ) (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (hBlackNonempty : (c.blackSelected (checkerboardSevenBlack hEven phase)).Nonempty) :
    error (k + 1) c ≤ (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) := by
  let black := checkerboardSevenBlack hEven phase
  obtain ⟨⟨x, z⟩, hRoot⟩ := hBlackNonempty
  obtain ⟨hEdge, hBlack⟩ := Cut.mem_blackSelected.mp hRoot
  have hx : x ∈ c.selected.image Prod.fst := Finset.mem_image.mpr ⟨(x, z), hEdge, rfl⟩
  have hSelected : 0 < (c.selectedAt x).card :=
    Finset.card_pos.mpr ⟨z, Cut.mem_selectedAt.mpr hEdge⟩
  have hDegree : (Gₛ).degree x ≤ 4 := by
    change ((Gₛ).neighborFinset x).card ≤ 4
    rw [starTorus_neighborFinset hL x]
    exact Finset.card_image_le.trans (by simp)
  have hMatrix (J : Inputs c x) : error k (starTorusWitnessChild c x J true) ≤
      (generalStopPrice (starTorusWitnessChild c x J true) black : ℝ) := by
    apply hGeneral
    unfold starTorusWitnessChild
    exact c.blackStar_eraseRoot black hStar (fun {_ _} ↦ checkerboardSevenBlack_adj hEven phase)
      x hSelected hDegree (fun _ _ ↦ hBlack) _ _ _
  by_cases hFresh : c.freshNeighbors x = ∅
  · exact (hStep c x .detached hx hFresh).trans
      (starTorus_blackDetachedDiscountedDeletionCharge_le hL hEven phase c x hStar hx hBlack
        hFresh error k hNonneg hMatrix)
  · have hFreshNonempty := Finset.nonempty_iff_ne_empty.mpr hFresh
    exact (hStep c x .mixed hx hFreshNonempty).trans
      (starTorus_blackMixedDiscountedDeletionCharge_le hL hEven phase c x hStar hx hBlack
        hFreshNonempty error k hNonneg hMatrix hZero hStarPrice)

end PEPSProofs.ReadoutBorn.CheckerboardStar
