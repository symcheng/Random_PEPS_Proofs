import PEPSProofs.CheckerboardStarPlanarCheckedRow
import PEPSProofs.CheckerboardStarPlanarGeneralStop
import PEPSProofs.CheckerboardStarPlanarRestart

/-! Interpret a checked star witness on the actual oriented torus cut.
The analytic inputs apply to the true child cuts and their physical
one-site charges. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- An actual torus branch pays its checked terminal price from the
empty, general, or canonical-star bound on that child cut. -/
theorem starTorus_checkedTerminalChild_bound {r : ℕ} (hL : 2 * (r + 2) < L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (node : PlanarWitnessNode) (frame : StarPlaneMotion) (hFrame : frame.PreservesColor)
    (hSummary : node.header.cut.map frame = (PlanarCutSummary.ofEdges R E).trim)
    (hValid : node.header.cut.ValidDeletion (starPlanarBlack (checkerboardSevenBlack hEven phase root))
      node.root node.deletion)
    (lookup : ℕ → Option PlanarWitnessHeader)
    (J : Finset StarPoint) (hJ : J ⊆ node.header.cut.fresh node.root) (keep : Bool)
    (cert : PlanarWitnessBound) (hTerm : ∀ index motion, cert ≠ .reference index motion) {upper : ℕ}
    (hChecked : node.checkChild (starPlanarBlack (checkerboardSevenBlack hEven phase root))
      lookup J keep cert = some upper)
    (value : Cut (torusGraph L L) → ℝ)
    (hZero : ∀ a, a.selected = ∅ → value a ≤ 0)
    (hGeneral : ∀ a, a.BlackStar (checkerboardSevenBlack hEven phase) →
      value a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hStarPrice : ∀ a (z : TorusVertex L L) (shape around : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z around) →
      value a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ)) :
    let chart := starTorusChart root turns
    let y := chart (frame.apply node.root)
    let K := (J.image frame.apply).image chart
    ∃ hK : K ⊆ c.trimForStar.freshNeighbors y,
      value (c.trimForStar.eraseRoot y K hK keep) ≤ realGrid upper := by
  intro chart y K
  let black := checkerboardSevenBlack hEven phase
  let planeBlack := starPlanarBlack (black root)
  let x := frame.apply node.root
  let T := starPlanarTrim R E
  let d := c.trimForStar
  let Kp := J.image frame.apply
  let nextR := insert x T
  let nextE := starPlanarChildEdges E x Kp keep
  have hMoved : node.header.cut.map frame = PlanarCutSummary.ofEdges T E := by
    rw [hSummary, PlanarCutSummary.trim_ofEdges]
  have hValidMoved := node.header.cut.validDeletion_map frame hFrame (black root) node.root node.deletion hValid
  rw [hMoved] at hValidMoved
  have hx : x ∈ E.image Prod.fst := by simpa only [PlanarCutSummary.endpoints_ofEdges] using hValidMoved.1
  have hBox : inOffsetBox r x := by
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hx
    exact heq ▸ (hE e he).1
  have hKp : Kp ⊆ starPlanarFresh T x := by
    have hImage : Kp ⊆ (node.header.cut.fresh node.root).image frame.apply := Finset.image_subset_image hJ
    rw [← PlanarCutSummary.fresh_map, hMoved] at hImage
    exact hImage
  obtain ⟨hRoot, hK, _, _, _, hChildR, hChildE, hBoxR, hBoxE, _⟩ :=
    starTorus_apply_planar_child hL root turns x c R E hRemoved hSelected hR hE hx Kp hKp keep
  let child := d.eraseRoot y K hK keep
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hRoot
  have hxy : (y, e.2) ∈ c.selected := (Prod.ext heq rfl : e = (y, e.2)) ▸ he
  have hNoCenter (f : StarPoint × StarPoint) (hf : f ∈ E) : f.2 ≠ x := by
    intro hfEq
    have hfOld : starTorusEdgeChart root turns f ∈ c.selected :=
      hSelected ▸ Finset.mem_image_of_mem _ hf
    have hfParent : chart f.2 ∈ c.removed := (c.valid _ hfOld).2.2
    have hxRemoved : chart x ∈ c.removed := hfEq ▸ hfParent
    exact (c.valid _ hxy).2.1 hxRemoved
  have hMovedChild : (node.child J keep).map frame = PlanarCutSummary.ofEdges nextR nextE := by
    unfold PlanarWitnessNode.child
    rw [← PlanarCutSummary.eraseRoot_map, hMoved]
    exact PlanarCutSummary.eraseRoot_ofEdges _ _ _ _ _ hNoCenter
  have hPriority (f : TorusVertex L L × TorusVertex L L) (hf : f ∈ d.blackSelected black) : black y = true := by
    rcases hValidMoved.2.1 with hBlack | hWhite
    · exact (starTorusChart_black hEven phase root turns x).trans hBlack
    · obtain ⟨heOld, heBlack⟩ := Cut.mem_blackSelected.mp hf
      change f ∈ c.selected at heOld
      rw [hSelected] at heOld
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp heOld
      have hgEnd : g.1 ∈ (PlanarCutSummary.ofEdges T E).endpoints :=
        (PlanarCutSummary.endpoints_ofEdges _ _).symm ▸ Finset.mem_image_of_mem _ hg
      have hColor := (starTorusChart_black hEven phase root turns g.1).trans (hWhite g.1 hgEnd)
      exact (Bool.false_ne_true (hColor.symm.trans heBlack)).elim
  have hPos : 0 < (d.selectedAt y).card := Finset.card_pos.mpr ⟨e.2, Cut.mem_selectedAt.mpr hxy⟩
  have hDegree : (torusGraph L L).degree y ≤ 4 := by
    change ((torusGraph L L).neighborFinset y).card ≤ 4
    rw [starTorus_neighborFinset (by omega) y]
    exact Finset.card_image_le.trans (by simp)
  have hTrimStar : d.BlackStar black := hStar
  have hChildStar : child.BlackStar black := d.blackStar_eraseRoot black hTrimStar
    (fun {_ _} h ↦ checkerboardSevenBlack_adj hEven phase h) y hPos hDegree hPriority K hK keep
  refine ⟨hK, ?_⟩
  change value child ≤ realGrid upper
  cases cert with
  | reference index motion => exact (hTerm index motion rfl).elim
  | generalStop trim =>
    have hInv : node.child J keep = (PlanarCutSummary.ofEdges nextR nextE).map frame.inverse := by
      rw [← hMovedChild, PlanarCutSummary.map_inverse]
    have hPrice := node.checkedGeneralStop_price_of_motion lookup (black root) J keep trim upper
      (PlanarCutSummary.ofEdges nextR nextE) frame.inverse (frame.inverse_preservesColor hFrame) hInv hChecked
    have hUpper := (starTorus_generalStopUpper_of_summary_trim (r := r + 1) (by omega) hEven phase root turns
      child nextR nextE hChildR hChildE hBoxR hBoxE hChildStar trim).trans hPrice
    exact (hGeneral child hChildStar).trans (hUpper ▸ generalStopPrice_le_realGrid child black)
  | blackStarStop trim =>
    have hData := (node.checkChild_blackStarStop_iff planeBlack lookup J keep trim upper).mp hChecked
    have hEnds : (if trim then (node.child J keep).trim else node.child J keep).endpoints =
        (node.child J keep).endpoints := by cases trim <;> rfl
    rw [hEnds] at hData
    obtain ⟨hCount, _, hBlack, hPrice⟩ := hData
    have hEndShape : nextE.image Prod.fst = (node.child J keep).endpoints.image frame.apply := by
      rw [← PlanarCutSummary.endpoints_map, hMovedChild, PlanarCutSummary.endpoints_ofEdges]
    have hCard : (nextE.image Prod.fst).card ≤ 3 := by
      rw [hEndShape, Finset.card_image_of_injective _ frame.leftInverse.injective]
      exact hCount
    have hColor : ∀ p ∈ nextE.image Prod.fst, planeBlack p = true := by
      rw [hEndShape]
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (frame.black_eq hFrame (black root) q).trans (hBlack q hq)
    have hUpper : planarRestartUpper true (nextE.image Prod.fst) = upper := by
      rw [hEndShape, planarRestartUpper_image_motion]
      exact hPrice
    by_cases hNonempty : (nextE.image Prod.fst).Nonempty
    · obtain ⟨z, shape, around, _, _, hShape, hReceiver, hRound⟩ :=
        starTorus_planarBlackStarStop_relaxation (r := r + 1) (by omega) hEven phase root turns child
          nextE hChildE hBoxE hChildStar hColor hNonempty hCard
      have hStop := hStarPrice child (chart z) shape around hShape
      have hReceiver' : (!(checkerboardSevenBlack hEven phase (chart z))) = true := by
        change (!(checkerboardSevenBlack hEven phase (starTorusChart root turns z))) = true
        cases hb : checkerboardSevenBlack hEven phase (starTorusChart root turns z) <;>
          simp [hb] at hReceiver ⊢
      rw [hReceiver'] at hStop
      exact hStop.trans ((realGrid_roundUp_ge (starPrice true shape)).trans
        (realGrid_mono (hRound.symm.trans hUpper).le))
    · have hEmpty : nextE = ∅ := Finset.image_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hNonempty)
      have hChildEmpty : child.selected = ∅ := hChildE.trans (Finset.image_eq_empty.mpr hEmpty)
      exact (hZero child hChildEmpty).trans (realGrid_nonneg _)
  | starRestart =>
    let movedNode : PlanarWitnessNode := { node with
      header := {node.header with cut := node.header.cut.map frame}
      root := x }
    have hShape : movedNode.header.cut = PlanarCutSummary.ofEdges T E := hMoved
    have hInputs : Kp ⊆ movedNode.header.cut.fresh movedNode.root := by
      rw [hShape]
      exact hKp
    have hSpectators : movedNode.header.cut.spectators movedNode.root =
        (node.header.cut.spectators node.root).image frame.apply := by
      change (node.header.cut.map frame).spectators (frame.apply node.root) = _
      rw [PlanarCutSummary.spectators, PlanarCutSummary.endpoints_map,
        ← Finset.image_erase frame.leftInverse.injective]
      rfl
    obtain ⟨hCard, hKeep, hPrice⟩ :=
      (node.checkChild_starRestart_iff planeBlack lookup J keep upper).mp hChecked
    have hCheckedMoved : movedNode.checkChild planeBlack lookup Kp keep .starRestart = some upper := by
      apply (movedNode.checkChild_starRestart_iff planeBlack lookup Kp keep upper).mpr
      refine ⟨(Finset.card_image_of_injective _ frame.leftInverse.injective).trans_le hCard, ?_, ?_⟩
      · exact hKeep.imp_right (fun hEmpty ↦ by rw [hSpectators, hEmpty, Finset.image_empty])
      · change planarRestartUpper (!(starPlanarBlack (black root) (frame.apply node.root)))
          (J.image frame.apply) = upper
        rw [frame.black_eq hFrame (black root), planarRestartUpper_image_motion]
        exact hPrice
    have hTrim := starTorus_trim_transport (r := r) (by omega) root turns c R E
      hRemoved hSelected hR (fun f hf ↦ (hE f hf).1)
    have hT : ∀ p ∈ T, inOffsetBox r p := by
      classical
      exact fun p hp ↦ hR p (Finset.filter_subset _ _ hp)
    obtain ⟨hActual, hNeighbors, hRelaxed, _, hNonempty⟩ :=
      starTorus_checkedRestart_relaxation (r := r) (by omega) hEven phase root turns d T E hTrim.1 hTrim.2
        hT movedNode hShape hBox lookup Kp hInputs keep upper hCheckedMoved
    by_cases hNe : Kp.Nonempty
    · obtain ⟨shape, around, hEdges, hRounded, _⟩ := hNonempty hNe
      have hActualEdges : child.selected =
          (starRepresentativeEdges shape).image (starTorusEdgeChart y around) :=
        hRelaxed.selected_eq.symm.trans hEdges
      refine (hStarPrice child y shape around hActualEdges).trans ?_
      rw [hRounded]
      exact realGrid_roundUp_ge _
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hNe
      have hIsoEmpty : (Cut.isolatedStar y K hNeighbors).selected = ∅ := by
        change K.image (fun v ↦ (v, y)) = ∅
        change (Kp.image chart).image _ = ∅
        rw [hEmpty, Finset.image_empty, Finset.image_empty]
      exact (hZero child (hRelaxed.selected_eq.symm.trans hIsoEmpty)).trans (realGrid_nonneg _)

variable [LinearOrder (TorusVertex L L)]

private theorem witnessInput_subset (c : Cut (torusGraph L L)) (y : TorusVertex L L) (K : Inputs c y) :
    K.val ⊆ c.freshNeighbors y := by
  have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
      TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  have hFresh : @Cut.freshNeighbors (TorusVertex L L) _
      (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
      _ _ c y = c.freshNeighbors y := by rw [hDec]
  exact (congrArg (fun S : Finset (TorusVertex L L) ↦ K.val ⊆ S) hFresh) ▸ Finset.mem_powerset.mp K.prop

/-- Delete the torus root with one of the actual ordered input subsets
used by a witness row. -/
def starTorusWitnessChild (c : Cut (torusGraph L L)) (y : TorusVertex L L) (K : Inputs c y) (keep : Bool) :
    Cut (torusGraph L L) :=
  c.eraseRoot y K.val (witnessInput_subset c y K) keep

private theorem starTorusWitnessChild_eq (c : Cut (torusGraph L L)) (y : TorusVertex L L)
    (K : Inputs c y) (J : Finset (TorusVertex L L)) (hSet : K.val = J)
    (hActual : J ⊆ c.freshNeighbors y) (keep : Bool) :
    starTorusWitnessChild c y K keep = c.eraseRoot y J hActual keep := by
  subst J
  rfl

/-- The complete checked witness bounds the normalized error at the
original torus cut. The one-site premise is the actual error estimate
with children on the expanded cut, accounting for trimming before the
deletion. The stopping premises are used only at smaller distances.
References require no additional analytical invariance premise. -/
theorem starTorus_checkedWitness_bound
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (table : PlanarWitnessTable)
    (hBlocks : ∀ i < table.blocks.size,
      table.checkBlock (starPlanarBlack (checkerboardSevenBlack hEven phase root)) i = true)
    (error : ℕ → Cut (torusGraph L L) → ℝ) (limit : ℕ)
    (hNonneg : ∀ k c, 0 ≤ error k c)
    (hZero : ∀ k < limit, ∀ c, c.selected = ∅ → error k c ≤ 0)
    (hGeneral : ∀ k < limit, ∀ c, c.BlackStar (checkerboardSevenBlack hEven phase) →
      error k c ≤ (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ))
    (hStarPrice : ∀ k < limit, ∀ c (z : TorusVertex L L) (shape around : Fin 4),
      c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z around) →
      error k c ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (hStep : ∀ (k : ℕ) (c : Cut (torusGraph L L)) (y : TorusVertex L L) (kind : PlanarDeletionKind),
      let d := c.trimForStar
      y ∈ c.selected.image Prod.fst →
      (match kind with
       | .detached => d.freshNeighbors y = ∅
       | .signed => (d.freshNeighbors y).Nonempty ∧ spectators d y = ∅
       | .mixed => (d.freshNeighbors y).Nonempty) →
      error (k + 1) c ≤ discountedDeletionCharge d (checkerboardSevenBlack hEven phase) y kind
        (fun K ↦ error k (starTorusWitnessChild d y K true))
        (fun K ↦ error k (starTorusWitnessChild d y K false)))
    {index distance r : ℕ} (node : PlanarWitnessNode) (hNode : table.node? index = some node)
    (hDistance : node.header.depth ≤ distance) (hLimit : distance ≤ limit)
    (hSize : 2 * (r + node.header.depth + 1) < L)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (frame : StarPlaneMotion) (hFrame : frame.PreservesColor)
    (hSummary : node.header.cut.map frame = (PlanarCutSummary.ofEdges R E).trim) :
    error distance c ≤ realGrid node.header.upper := by
  induction hDepthEq : node.header.depth using Nat.strong_induction_on generalizing index distance r node c R E frame with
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
    have hPrev : k < limit := by dsimp only [k]; omega
    have hSucc : k + 1 = distance := by dsimp only [k]; omega
    obtain ⟨_, hRoot, hGeometry, matrix, scalar, witnessSubset, hSubsets, hLedger, hBound⟩ :=
      starTorus_checkedRow_chargeAt_le (r := r) (by omega) hEven phase root turns c R E
        hRemoved hSelected hR hE node frame hFrame hSummary table.lookup hChecked
    have hChild (K : Inputs d y) (keep : Bool) (cert : PlanarWitnessBound) (upper : ℕ)
        (hc : node.checkChild planeBlack table.lookup (witnessSubset K) keep cert = some upper) :
        error k (starTorusWitnessChild d y K keep) ≤ realGrid upper := by
      obtain ⟨hJ, hSet⟩ := hSubsets K
      by_cases hTerm : ∀ index motion, cert ≠ .reference index motion
      · obtain ⟨hK, hPrice⟩ := starTorus_checkedTerminalChild_bound hStepBox hEven phase root turns c R E
          hRemoved hSelected hR hE hStar node frame hFrame hSummary hReady.2.1 table.lookup
          (witnessSubset K) hJ keep cert hTerm hc (error k) (hZero k hPrev) (hGeneral k hPrev) (hStarPrice k hPrev)
        rw [starTorusWitnessChild_eq d y K _ hSet hK keep]
        exact hPrice
      · simp only [not_forall, not_not] at hTerm
        obtain ⟨childIndex, motion, rfl⟩ := hTerm
        obtain ⟨_, _, hK, _, hBlack, hChildR, hChildE, hBoxR, hBoxE, other, hOther, _,
          hNewDepth, hUpper, _, hNextFrame, _, hFrameCut⟩ :=
          starTorus_checkedReference_child hStepBox hEven phase root turns c R E hRemoved hSelected hR hE hStar
            table hBlocks node frame hFrame hSummary hReady.2.1 (witnessSubset K) hJ keep motion hc
        rw [starTorusWitnessChild_eq d y K _ hSet hK keep, ← hUpper]
        exact ih other.header.depth (by omega) other hOther (by dsimp only [k]; omega) hPrev.le
          (by omega) _ _ _ hChildR hChildE hBoxR hBoxE hBlack _ hNextFrame hFrameCut rfl
    let v (K : Inputs d y) := error k (starTorusWitnessChild d y K true)
    let u (K : Inputs d y) := error k (starTorusWitnessChild d y K false)
    have hMatrix (K : Inputs d y) : v K ≤ realGrid (matrix (witnessSubset K)) := by
      obtain ⟨input, _, _, hPrice, _⟩ := hLedger (witnessSubset K) (hSubsets K).1
      exact hChild K true input.matrix _ hPrice
    have hScalar (hm : node.deletion = .mixed) (K : Inputs d y) : u K ≤ realGrid (scalar (witnessSubset K)) := by
      obtain ⟨input, _, _, _, hPrice⟩ := hLedger (witnessSubset K) (hSubsets K).1
      rw [ite_eq_left hm] at hPrice
      exact hChild K false input.scalar _ hPrice
    rw [← hSucc]
    exact (hStep k c y node.deletion hRoot hGeometry).trans
      (hBound v u (fun _ ↦ hNonneg _ _) (fun _ ↦ hNonneg _ _) hMatrix hScalar)

end PEPSProofs.ReadoutBorn.CheckerboardStar
