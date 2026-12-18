import PEPSProofs.CheckerboardStarTorusWitnessRecursion
import PEPSProofs.CheckerboardStarExactRelaxation

/-! Interpret the checked witness on a retained planar history while
the error remains on the original actual torus cuts. Legal actual input
subsets use their original child errors. Restored witness inputs cost
zero in the relaxation comparison. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

private theorem starTorus_degree_four (hL : 3 ≤ L) (x : TorusVertex L L) :
    (torusGraph L L).degree x = 4 := by
  change ((torusGraph L L).neighborFinset x).card = 4
  rw [starTorus_neighborFinset hL x]
  have hInj : Function.Injective (fun i ↦ torusOffset x (starSpoke i)) := by
    intro i j he
    exact starSpoke_injective (starTorusChart_injOn (r := 1) (by omega) x 0
      (starSpoke_inOffsetBox i) (starSpoke_inOffsetBox j) he)
  rw [Finset.card_image_of_injective _ hInj]
  decide +kernel

private theorem starTorus_generalStopPrice_nonneg (c : Cut (torusGraph L L)) (black : TorusVertex L L → Bool) :
    0 ≤ (generalStopPrice c black : ℝ) := by
  have h : 0 ≤ generalStopPrice c black := by
    unfold generalStopPrice
    split
    · exact le_rfl
    · exact mul_nonneg (by unfold mixedFactor; positivity)
        (Multiset.prod_nonneg (cutWeightPrices_nonneg c black))
  exact_mod_cast h

private theorem starTorus_starPrice_nonneg (black : Bool) (shape : Fin 4) :
    0 ≤ (starPrice black shape : ℝ) := by
  have h : 0 ≤ starPrice black shape := by cases black <;> fin_cases shape <;> decide +kernel
  exact_mod_cast h

variable [LinearOrder (TorusVertex L L)]

private theorem witnessChild_sameInput (d : Cut (torusGraph L L)) (y : TorusVertex L L)
    (K : Inputs d y) (S : Finset (TorusVertex L L)) (hS : K.val = S)
    (hFresh : S ⊆ d.freshNeighbors y) (keep : Bool) :
    starTorusWitnessChild d y K keep = d.eraseRoot y S hFresh keep := by
  subst S
  rfl

set_option maxHeartbeats 1600000 in
/-- The relaxed chart bounds the normalized error of the original cut.
The analytic deletion estimate uses only the original cut and its
actual children. The relaxation comparison transports upper bounds on
those errors, while the recursive reference changes only the witness
coordinates and preserves the actual child history. -/
theorem starTorus_checkedWitness_bound_of_relaxation
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (table : PlanarWitnessTable)
    (hBlocks : ∀ i < table.blocks.size,
      table.checkBlock (starPlanarBlack (checkerboardSevenBlack hEven phase root)) i = true)
    (error : ℕ → Cut (torusGraph L L) → ℝ) (limit : ℕ)
    (hNonneg : ∀ k a, 0 ≤ error k a)
    (hZero : ∀ k < limit, ∀ a, a.selected = ∅ → error k a ≤ 0)
    (hGeneral : ∀ k < limit, ∀ a, a.BlackStar (checkerboardSevenBlack hEven phase) →
      error k a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hStarPrice : ∀ k < limit, ∀ a (z : TorusVertex L L) (shape around : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z around) →
      error k a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (hStep : ∀ (k : ℕ) (a : Cut (torusGraph L L)) (y : TorusVertex L L) (kind : PlanarDeletionKind),
      y ∈ a.selected.image Prod.fst →
      (match kind with
       | .detached => a.freshNeighbors y = ∅
       | .signed => (a.freshNeighbors y).Nonempty ∧ spectators a y = ∅
       | .mixed => (a.freshNeighbors y).Nonempty) →
      error (k + 1) a ≤ discountedDeletionCharge a (checkerboardSevenBlack hEven phase) y kind
        (fun K ↦ error k (starTorusWitnessChild a y K true))
        (fun K ↦ error k (starTorusWitnessChild a y K false)))
    {index distance r : ℕ} (node : PlanarWitnessNode) (hNode : table.node? index = some node)
    (hDistance : node.header.depth ≤ distance) (hLimit : distance ≤ limit)
    (hSize : 2 * (r + node.header.depth + 1) < L)
    (actual c : Cut (torusGraph L L)) (hRelax : actual.Relaxation c)
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (frame : StarPlaneMotion) (hFrame : frame.PreservesColor)
    (hSummary : node.header.cut.map frame = (PlanarCutSummary.ofEdges R E).trim) :
    error distance actual ≤ realGrid node.header.upper := by
  classical
  induction hDepthEq : node.header.depth using Nat.strong_induction_on
    generalizing index distance r node actual c R E frame with
  | h depth ih =>
    let black := checkerboardSevenBlack hEven phase
    let planeBlack := starPlanarBlack (black root)
    let y := starTorusChart root turns (frame.apply node.root)
    let d := c.trimForStar
    let k := distance - 1
    have hChecked := table.checked_of_node planeBlack hBlocks hNode
    have hReady := node.check_sound planeBlack table.lookup hChecked
    have hPositive := hReady.1
    have hStepBox : 2 * (r + 2) < L := by omega
    have hDegree (x : TorusVertex L L) : (torusGraph L L).degree x = 4 :=
      starTorus_degree_four (by omega) x
    have hDegreeLe (x : TorusVertex L L) : (torusGraph L L).degree x ≤ 4 := (hDegree x).le
    have hPrev : k < limit := by dsimp only [k]; omega
    have hSucc : k + 1 = distance := by dsimp only [k]; omega
    obtain ⟨_, hRoot, hGeometry, matrix, scalar, witnessSubset, hSubsets, hLedger, hBound⟩ :=
      starTorus_checkedRow_chargeAt_le (r := r) (by omega) hEven phase root turns c R E
        hRemoved hSelected hR hE node frame hFrame hSummary table.lookup hChecked
    have hPair : actual.Relaxation d :=
      ⟨c.trimForStar_relaxation.removed_subset.trans hRelax.removed_subset,
        c.trimForStar_relaxation.selected_eq.trans hRelax.selected_eq⟩
    let embed := inputEmbedding hPair y
    have hActualRoot : y ∈ actual.selected.image Prod.fst := hRelax.selected_eq ▸ hRoot
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hActualRoot
    have hyEdge : (y, e.2) ∈ actual.selected := (Prod.ext heq rfl : e = (y, e.2)) ▸ he
    have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
        TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
    have hPos : 0 < @Finset.card _ (@Cut.selectedAt (TorusVertex L L)
        (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
        _ actual y) := by
      rw [hDec]
      exact Finset.card_pos.mpr ⟨e.2, Cut.mem_selectedAt.mpr hyEdge⟩
    have hChild (J : Inputs actual y) (keep : Bool) (cert : PlanarWitnessBound) (upper : ℕ)
        (hc : node.checkChild planeBlack table.lookup (witnessSubset (embed J)) keep cert = some upper) :
        error k (starTorusWitnessChild actual y J keep) ≤ realGrid upper := by
      let K := embed J
      let aChild := starTorusWitnessChild actual y J keep
      obtain ⟨hJ, hSet⟩ := hSubsets K
      have hChildPair : aChild.Relaxation (starTorusWitnessChild d y K keep) := by
        refine ⟨Finset.insert_subset_insert _ hPair.removed_subset, ?_⟩
        simp only [aChild, starTorusWitnessChild, Cut.eraseRoot, hPair.selected_eq]
        rfl
      by_cases hTerm : ∀ index motion, cert ≠ .reference index motion
      · let value (s : Cut (torusGraph L L)) := if aChild.Relaxation s then error k aChild else 0
        have hZero' (s : Cut (torusGraph L L)) (hEmpty : s.selected = ∅) : value s ≤ 0 := by
          by_cases hs : aChild.Relaxation s
          · simpa only [value, ite_eq_left hs] using hZero k hPrev aChild (hs.selected_eq.symm.trans hEmpty)
          · simp [value, hs]
        have hGeneral' (s : Cut (torusGraph L L)) (hsStar : s.BlackStar black) :
            value s ≤ (generalStopPrice s black : ℝ) := by
          by_cases hs : aChild.Relaxation s
          · have haStar : aChild.BlackStar black := by
              simpa only [Cut.BlackStar, Cut.blackSelected, hs.selected_eq] using hsStar
            simp only [value, ite_eq_left hs]
            have hPriceEq (q : Cut (torusGraph L L)) :
                @generalStopPrice (TorusVertex L L) _
                  (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
                  _ _ q black = generalStopPrice q black := by rw [hDec]
            have hPrice := generalStopPrice_le_of_relaxation hs hDegreeLe black
            rw [hPriceEq, hPriceEq] at hPrice
            exact (hGeneral k hPrev aChild haStar).trans (Rat.cast_mono hPrice)
          · simpa only [value, ite_eq_right hs] using starTorus_generalStopPrice_nonneg s black
        have hStarPrice' (s : Cut (torusGraph L L)) (z : TorusVertex L L) (shape around : Fin 4)
            (hsEdges : s.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z around)) :
            value s ≤ (starPrice (!(black z)) shape : ℝ) := by
          by_cases hs : aChild.Relaxation s
          · simpa only [value, ite_eq_left hs] using
              hStarPrice k hPrev aChild z shape around (hs.selected_eq.symm.trans hsEdges)
          · simpa only [value, ite_eq_right hs] using starTorus_starPrice_nonneg (!(black z)) shape
        obtain ⟨hK, hPrice⟩ := starTorus_checkedTerminalChild_bound hStepBox hEven phase root turns c R E
          hRemoved hSelected hR hE hStar node frame hFrame hSummary hReady.2.1 table.lookup
          (witnessSubset K) hJ keep cert hTerm hc value hZero' hGeneral' hStarPrice'
        have hWitnessEq := witnessChild_sameInput d y K _ hSet hK keep
        rw [← hWitnessEq] at hPrice
        simpa only [value, ite_eq_left hChildPair] using hPrice
      · simp only [not_forall, not_not] at hTerm
        obtain ⟨childIndex, motion, rfl⟩ := hTerm
        obtain ⟨_, _, hK, _, hBlack, hChildR, hChildE, hBoxR, hBoxE, other, hOther, _,
          hNewDepth, hUpper, _, hNextFrame, _, hFrameCut⟩ :=
          starTorus_checkedReference_child hStepBox hEven phase root turns c R E hRemoved hSelected hR hE hStar
            table hBlocks node frame hFrame hSummary hReady.2.1 (witnessSubset K) hJ keep motion hc
        have hWitnessEq := witnessChild_sameInput d y K _ hSet hK keep
        rw [hWitnessEq] at hChildPair
        rw [← hUpper]
        exact ih other.header.depth (by omega) other hOther (by dsimp only [k]; omega) hPrev.le
          (by omega) aChild _ hChildPair _ _ hChildR hChildE hBoxR hBoxE hBlack _ hNextFrame hFrameCut rfl
    let base (keep : Bool) (J : Inputs actual y) := error k (starTorusWitnessChild actual y J keep)
    let lift (keep : Bool) := Function.extend embed (base keep) (fun _ ↦ (0 : ℝ))
    have hLift_apply (keep : Bool) (J : Inputs actual y) : lift keep (embed J) = base keep J :=
      embed.injective.extend_apply _ _ _
    have hLift_nonneg (keep : Bool) (K : Inputs d y) : 0 ≤ lift keep K := by
      by_cases hImage : ∃ J, embed J = K
      · obtain ⟨J, rfl⟩ := hImage
        rw [hLift_apply]
        exact hNonneg _ _
      · unfold lift
        rw [Function.extend_apply' _ _ _ hImage]
    have hMatrix (K : Inputs d y) : lift true K ≤ realGrid (matrix (witnessSubset K)) := by
      by_cases hImage : ∃ J, embed J = K
      · obtain ⟨J, rfl⟩ := hImage
        obtain ⟨input, _, _, hPrice, _⟩ := hLedger _ (hSubsets (embed J)).1
        rw [hLift_apply]
        exact hChild J true input.matrix _ hPrice
      · unfold lift
        rw [Function.extend_apply' _ _ _ hImage]
        exact realGrid_nonneg _
    have hScalar (hm : node.deletion = .mixed) (K : Inputs d y) :
        lift false K ≤ realGrid (scalar (witnessSubset K)) := by
      by_cases hImage : ∃ J, embed J = K
      · obtain ⟨J, rfl⟩ := hImage
        obtain ⟨input, _, _, _, hPrice⟩ := hLedger _ (hSubsets (embed J)).1
        rw [ite_eq_left hm] at hPrice
        rw [hLift_apply]
        exact hChild J false input.scalar _ hPrice
      · unfold lift
        rw [Function.extend_apply' _ _ _ hImage]
        exact realGrid_nonneg _
    have orderedFresh (s : Cut (torusGraph L L)) :
        @Cut.freshNeighbors (TorusVertex L L) _
          (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
          _ _ s y = s.freshNeighbors y := by rw [hDec]
    have hGeoOrder :
        match node.deletion with
        | .detached => @Cut.freshNeighbors (TorusVertex L L) _
            (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
            _ _ d y = ∅
        | .signed => (@Cut.freshNeighbors (TorusVertex L L) _
            (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
            _ _ d y).Nonempty ∧ spectators d y = ∅
        | .mixed => (@Cut.freshNeighbors (TorusVertex L L) _
            (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
            _ _ d y).Nonempty := by
      cases hk : node.deletion <;> simpa only [hk, orderedFresh] using hGeometry
    obtain ⟨actualKind, hActualKind, hCharge⟩ :=
      discountedDeletionCharge_le_of_relaxation hPair hDegreeLe black y (hDegree y) hPos node.deletion hGeoOrder
        (base true) (base false) (lift true) (lift false) (fun _ ↦ hNonneg _ _)
        (hLift_nonneg true) (hLift_nonneg false) (fun J ↦ (hLift_apply true J).ge)
        (fun J ↦ (hLift_apply false J).ge)
    have hGeoActual :
        match actualKind with
        | .detached => actual.freshNeighbors y = ∅
        | .signed => (actual.freshNeighbors y).Nonempty ∧ spectators actual y = ∅
        | .mixed => (actual.freshNeighbors y).Nonempty := by
      cases actualKind <;> simpa only [orderedFresh] using hActualKind
    have hActualStep : error (k + 1) actual ≤
        discountedDeletionCharge actual black y actualKind (base true) (base false) := by
      cases actualKind
      · exact hStep k actual y .detached hActualRoot hGeoActual
      · exact hStep k actual y .signed hActualRoot hGeoActual
      · exact hStep k actual y .mixed hActualRoot hGeoActual
    rw [← hSucc]
    exact hActualStep.trans
      (hCharge.trans (hBound (lift true) (lift false) (hLift_nonneg true) (hLift_nonneg false) hMatrix hScalar))

end PEPSProofs.ReadoutBorn.CheckerboardStar
