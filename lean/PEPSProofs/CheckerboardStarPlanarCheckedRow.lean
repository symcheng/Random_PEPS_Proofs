import PEPSProofs.CheckerboardStarPlanarReference
import PEPSProofs.CheckerboardStarPlanarWitnessLinear
import PEPSProofs.CheckerboardStarPlanarWitnessMotion

/-! A checked witness ledger pays for the corresponding real deletion
charge on the torus, using the original chart and the same fresh subsets. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The real local charge for a detached, signed, or mixed deletion at
the distance-induction rate. The detached row uses the sole empty input. -/
noncomputable def discountedDeletionCharge (c : Cut G) (black : V → Bool) (x : V)
    (kind : PlanarDeletionKind) (v u : Inputs c x → ℝ) : ℝ :=
  let o := (c.profile x).1
  let t := (c.profile x).2
  let b := black x
  let X := ∑ J, v J / (inputDivisor c x J : ℝ)
  let Y := (∏ y ∈ spectators c x, (endpointHaar c black y : ℝ)) *
    ∑ J, u J / (inputDivisor c x J : ℝ)
  (match kind with
   | .detached => (detached b o t : ℝ) * v ⟨∅, Finset.empty_mem_powerset _⟩
   | .signed => (signedPrice b o t : ℝ) * X
   | .mixed => (matrixPrice b o t : ℝ) * X + (scalarPrice b o t : ℝ) * Y +
       (crossPrice b o t : ℝ) * Real.sqrt (X * Y)) / ((99999 : ℝ) / 100000)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

/-- The ledger covers every actual input of the expanded torus cut. If
the children obey the checked prices, the real discounted charge is at
most the price in the witness header. The expanded cut is the two-step
trim used by the finite comparison. -/
theorem starTorus_checkedRow_chargeAt_le {r : ℕ} (hL : 2 * (r + 1) < L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (node : PlanarWitnessNode) (frame : StarPlaneMotion) (hFrame : frame.PreservesColor)
    (hSummary : node.header.cut.map frame = (PlanarCutSummary.ofEdges R E).trim)
    (lookup : ℕ → Option PlanarWitnessHeader)
    (hCheck : node.check (starPlanarBlack (checkerboardSevenBlack hEven phase root)) lookup = true) :
    let black := checkerboardSevenBlack hEven phase
    let planarBlack := starPlanarBlack (black root)
    let chart := starTorusChart root turns
    let y := chart (frame.apply node.root)
    let d := c.trimForStar
    0 < node.header.depth ∧ y ∈ c.selected.image Prod.fst ∧
    (match node.deletion with
     | .detached => d.freshNeighbors y = ∅
     | .signed => (d.freshNeighbors y).Nonempty ∧ spectators d y = ∅
     | .mixed => (d.freshNeighbors y).Nonempty) ∧
    ∃ (matrix scalar : Finset StarPoint → ℕ) (witnessSubset : Inputs d y → Finset StarPoint),
      (∀ K, witnessSubset K ⊆ node.header.cut.fresh node.root ∧
        K.val = ((witnessSubset K).image frame.apply).image chart) ∧
      (∀ J ⊆ node.header.cut.fresh node.root, ∃ input ∈ node.inputs,
        input.subset = J ∧ node.checkChild planarBlack lookup J true input.matrix = some (matrix J) ∧
        (if node.deletion = .mixed then node.checkChild planarBlack lookup J false input.scalar
          else some 0) = some (scalar J)) ∧
      ∀ (v u : Inputs d y → ℝ),
        (∀ K, 0 ≤ v K) → (∀ K, 0 ≤ u K) →
        (∀ K, v K ≤ realGrid (matrix (witnessSubset K))) →
        (node.deletion = .mixed → ∀ K, u K ≤ realGrid (scalar (witnessSubset K))) →
        discountedDeletionCharge d black y node.deletion v u ≤ realGrid node.header.upper := by
  intro black planarBlack chart y d
  obtain ⟨hDepth, hValid, matrix, scalar, hLedger, hUpper⟩ :=
    node.check_sound planarBlack lookup hCheck
  let x := frame.apply node.root
  let T := starPlanarTrim R E
  have hSummary' : node.header.cut.map frame = PlanarCutSummary.ofEdges T E := by
    rw [hSummary, PlanarCutSummary.trim_ofEdges]
  have hValidMoved : (PlanarCutSummary.ofEdges T E).ValidDeletion planarBlack x node.deletion := by
    rw [← hSummary']
    exact node.header.cut.validDeletion_map frame hFrame (black root) node.root node.deletion hValid
  have hEndpoint : x ∈ E.image Prod.fst := by simpa only [PlanarCutSummary.endpoints_ofEdges] using hValidMoved.1
  have hx : inOffsetBox r x := by
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hEndpoint
    exact heq ▸ (hE e he).1
  have hRoot : y ∈ c.selected.image Prod.fst := by
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hEndpoint
    rw [hSelected, Finset.image_image]
    exact Finset.mem_image.mpr ⟨e, he, congrArg chart heq⟩
  have hTrim := starTorus_trim_transport (r := r) (by omega) root turns c R E
    hRemoved hSelected hR (fun e he ↦ (hE e he).1)
  have hT : ∀ p ∈ T, inOffsetBox r p := by
    classical
    exact fun p hp ↦ hR p (Finset.filter_subset _ _ hp)
  have hLegal (e : StarPoint × StarPoint) (he : e ∈ E) : e.2 ∈ starPlanarNeighbors e.1 ∧ e.2 ∈ T := by
    have hActual : starTorusEdgeChart root turns e ∈ d.selected :=
      hTrim.2 ▸ Finset.mem_image_of_mem _ he
    obtain ⟨hAdj, _, hParent⟩ := d.valid _ hActual
    have hBig : inOffsetBox (r + 1) e.2 := ⟨(hE e he).2.1.trans (by omega), (hE e he).2.2.trans (by omega)⟩
    have hNeighbor := (starTorusChart_adj_iff (by omega) root turns (hE e he).1 hBig).mp hAdj
    rw [hTrim.1] at hParent
    obtain ⟨p, hp, hpImage⟩ := Finset.mem_image.mp hParent
    have hpEq : p = e.2 := starTorusChart_injOn (by omega) root turns (hT p hp) (hE e he).2 hpImage
    exact ⟨(mem_starPlanarNeighbors_iff e.1 e.2).mpr hNeighbor, hpEq ▸ hp⟩
  let e := starTorus_checkerInputEquiv hL root turns d T hTrim.1 hT x hx
  let unmove (J : Finset StarPoint) := J.image frame.unapply
  let witnessSubset (K : Inputs d y) := unmove (e.symm K).val
  have hFresh : starPlanarFresh T x = (node.header.cut.fresh node.root).image frame.apply := by
    rw [← PlanarCutSummary.fresh_map, hSummary']
    rfl
  have hForward (J : Finset StarPoint) : (unmove J).image frame.apply = J := by
    have hCancel : frame.apply ∘ frame.unapply = id := funext frame.rightInverse
    dsimp only [unmove]
    rw [Finset.image_image, hCancel, Finset.image_id]
  have hBackward (J : Finset StarPoint) : unmove (J.image frame.apply) = J := by
    have hCancel : frame.unapply ∘ frame.apply = id := funext frame.leftInverse
    dsimp only [unmove]
    rw [Finset.image_image, hCancel, Finset.image_id]
  have hSubsets (K : Inputs d y) : witnessSubset K ⊆ node.header.cut.fresh node.root ∧
      K.val = ((witnessSubset K).image frame.apply).image chart := by
    refine ⟨(Finset.image_subset_image_iff frame.leftInverse.injective).mp ?_, ?_⟩
    · rw [← hFresh]
      change (unmove (e.symm K).val).image frame.apply ⊆ starPlanarFresh T x
      rw [hForward]
      exact Finset.mem_powerset.mp (e.symm K).prop
    · change K.val = ((unmove (e.symm K).val).image frame.apply).image chart
      rw [hForward]
      have he := congrArg Subtype.val (e.apply_symm_apply K)
      exact he.symm
  let matrixMoved (J : Finset StarPoint) := matrix (unmove J)
  let scalarMoved (J : Finset StarPoint) := scalar (unmove J)
  have hMappedCharge :
      ((PlanarCutSummary.ofEdges T E).deletionRow planarBlack x node.deletion matrixMoved scalarMoved).chargeAt
        99999 100000 ≤ node.header.upper := by
    rw [← hSummary', PlanarCutSummary.deletionRow_map _ _ hFrame (black root) node.root node.deletion
      matrix scalar matrixMoved scalarMoved
      (fun J _ ↦ congrArg matrix (hBackward J)) (fun J _ ↦ congrArg scalar (hBackward J))]
    exact hUpper
  have hBound := realGrid_mono hMappedCharge
  have hBlack (p : StarPoint) : black (chart p) = planarBlack p :=
    starTorusChart_black hEven phase root turns p
  have hGeometry :
      match node.deletion with
      | .detached => d.freshNeighbors y = ∅
      | .signed => (d.freshNeighbors y).Nonempty ∧ spectators d y = ∅
      | .mixed => (d.freshNeighbors y).Nonempty := by
    have hKind := hValidMoved.2.2
    cases hk : node.deletion with
    | detached =>
      rw [hk] at hKind
      exact (starTorus_planarDetachedGeometry hL root turns d T E hTrim.1 hT x hx hKind).1
    | signed =>
      rw [hk] at hKind
      exact starTorus_planarSignedGeometry hL root turns d T E hTrim.1 hTrim.2 hT x hx hKind.1 hKind.2
    | mixed =>
      rw [hk] at hKind
      rw [starTorus_fresh_transport hL root turns x hx d T hTrim.1 hT]
      exact Finset.Nonempty.image hKind _
  refine ⟨hDepth, hRoot, hGeometry, matrix, scalar, witnessSubset, hSubsets, hLedger, ?_⟩
  intro v u hv hu hV hU
  have hDec : @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› =
      TNLean.PEPS.instDecidableEqTorusVertex L L := Subsingleton.elim _ _
  have hProfile :
      @Cut.profile (TorusVertex L L) _
        (fun a b ↦ @LinearOrder.toDecidableEq (TorusVertex L L) ‹LinearOrder (TorusVertex L L)› a b)
        _ _ d y = d.profile y := by rw [hDec]
  unfold discountedDeletionCharge
  rw [hProfile]
  have hKind := hValidMoved.2.2
  cases hk : node.deletion with
  | detached =>
    rw [hk] at hKind hBound
    let K₀ : Inputs d y := ⟨∅, Finset.empty_mem_powerset _⟩
    have hEmpty : witnessSubset K₀ = ∅ := by
      have hK := (hSubsets K₀).2
      change ∅ = _ at hK
      exact Finset.image_eq_empty.mp (Finset.image_eq_empty.mp hK.symm)
    have hAtMost : v K₀ ≤ realGrid (matrixMoved ∅) := by
      simpa only [hEmpty, matrixMoved, unmove, Finset.image_empty] using hV K₀
    exact (starTorus_planarDetachedTerminalRow_chargeAt_le hL root turns d T E hTrim.1 hTrim.2 hT hE hLegal
      black planarBlack x hx (hBlack x) hKind matrixMoved scalarMoved (v K₀) (hv K₀) hAtMost).2.2.trans hBound
  | signed =>
    rw [hk] at hKind hBound
    exact (starTorus_planarSignedTerminalRow_chargeAt_le hL root turns d T E hTrim.1 hTrim.2 hT hE hLegal
      black planarBlack x hx (hBlack x) hKind.1 hKind.2 matrixMoved scalarMoved v hv hV).2.2.trans hBound
  | mixed =>
    rw [hk] at hBound
    exact (starTorus_planarMixedTerminalRow_chargeAt_le hL root turns d T E hTrim.1 hTrim.2 hT hE hLegal
      black planarBlack (fun p _ ↦ hBlack p) x hx hEndpoint matrixMoved scalarMoved v u hv hu hV
      (hU hk)).trans hBound

end PEPSProofs.ReadoutBorn.CheckerboardStar
