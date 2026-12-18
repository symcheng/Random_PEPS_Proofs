import PEPSProofs.CheckerboardStarPlanarWitness
import PEPSProofs.CheckerboardStarRelaxation

/-! Restart prices depend on the receiver color and the geometric shape,
and the corresponding oriented torus star remains legal after forgetting
old deletions. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

private def motionCoordinate (reflect : Bool) (shift z : ℤ) : ℤ :=
  (if reflect then -z else z) + shift

private theorem motionCoordinate_injective (reflect : Bool) (shift : ℤ) :
    Function.Injective (motionCoordinate reflect shift) := by
  cases reflect <;> intro a b h <;> simp [motionCoordinate] at h <;> omega

private theorem starPlaneMotion_axis_cards (m : StarPlaneMotion) (J : Finset StarPoint) :
    ((J.image m.apply).image Prod.fst).card =
      (J.image (if m.swapAxes then Prod.snd else Prod.fst)).card ∧
    ((J.image m.apply).image Prod.snd).card =
      (J.image (if m.swapAxes then Prod.fst else Prod.snd)).card := by
  rcases m with ⟨swap, rx, ry, shift⟩
  let first : StarPoint → ℤ := if swap then Prod.snd else Prod.fst
  let second : StarPoint → ℤ := if swap then Prod.fst else Prod.snd
  let m : StarPlaneMotion := ⟨swap, rx, ry, shift⟩
  have hFirst : Prod.fst ∘ m.apply = motionCoordinate rx shift.1 ∘ first := by
    cases swap <;> cases rx <;> rfl
  have hSecond : Prod.snd ∘ m.apply = motionCoordinate ry shift.2 ∘ second := by
    cases swap <;> cases ry <;> rfl
  change ((J.image m.apply).image Prod.fst).card = (J.image first).card ∧
    ((J.image m.apply).image Prod.snd).card = (J.image second).card
  constructor
  · rw [Finset.image_image, hFirst, ← Finset.image_image,
      Finset.card_image_of_injective _ (motionCoordinate_injective rx shift.1)]
  · rw [Finset.image_image, hSecond, ← Finset.image_image,
      Finset.card_image_of_injective _ (motionCoordinate_injective ry shift.2)]

/-- A rigid square motion can swap the axes but preserves the axis
alignment of a pair and the number of receivers. -/
theorem planarRestartUpper_image_motion (m : StarPlaneMotion) (black : Bool) (J : Finset StarPoint) :
    planarRestartUpper black (J.image m.apply) = planarRestartUpper black J := by
  obtain ⟨hFirst, hSecond⟩ := starPlaneMotion_axis_cards m J
  have hAligned :
      ((J.image m.apply).image Prod.fst).card = 1 ∨ ((J.image m.apply).image Prod.snd).card = 1 ↔
      (J.image Prod.fst).card = 1 ∨ (J.image Prod.snd).card = 1 := by
    rw [hFirst, hSecond]
    cases m.swapAxes <;> simp [or_comm]
  unfold planarRestartUpper
  rw [Finset.card_image_of_injective _ m.leftInverse.injective]
  simp only [hAligned]

private def starTurnAndTranslate (turns : Fin 4) (center : StarPoint) : StarPlaneMotion :=
  ![⟨false, false, false, center⟩, ⟨true, true, false, center⟩,
    ⟨false, true, true, center⟩, ⟨true, false, true, center⟩] turns

private theorem starTurnAndTranslate_apply (turns : Fin 4) (center p : StarPoint) :
    (starTurnAndTranslate turns center).apply p = center + starQuarterTurn turns p := by
  fin_cases turns <;> apply Prod.ext <;> exact add_comm _ _

/-- The endpoints of the four canonical proper stars. -/
def starRepresentativeSites (shape : Fin 4) : Finset StarPoint :=
  (starRepresentative shape).image starSpoke

@[simp] theorem starRepresentativeEdges_endpoints (shape : Fin 4) :
    (starRepresentativeEdges shape).image Prod.fst = starRepresentativeSites shape := by
  rw [starRepresentativeEdges, Finset.image_image]
  rfl

/-- The compact checker recovers the canonical tariff in all four shapes
with either receiver color. -/
theorem planarRestartUpper_representative (black : Bool) (shape : Fin 4) :
    planarRestartUpper black (starRepresentativeSites shape) = roundUp (starPrice black shape) := by
  fin_cases shape
  · have hSize : (starRepresentativeSites 0).card = 1 := by decide +kernel
    simp [planarRestartUpper, hSize]
  · have hSize : (starRepresentativeSites 1).card = 2 := by decide +kernel
    have hPair : ((starRepresentativeSites 1).image Prod.fst).card = 1 ∨
        ((starRepresentativeSites 1).image Prod.snd).card = 1 := by decide +kernel
    simp [planarRestartUpper, hSize, hPair]
  · have hSize : (starRepresentativeSites 2).card = 2 := by decide +kernel
    have hPair : ¬ (((starRepresentativeSites 2).image Prod.fst).card = 1 ∨
        ((starRepresentativeSites 2).image Prod.snd).card = 1) := by decide +kernel
    simp [planarRestartUpper, hSize, hPair]
  · have hSize : (starRepresentativeSites 3).card = 3 := by decide +kernel
    simp [planarRestartUpper, hSize]

/-- Any nonempty proper planar neighbor set has a canonical shape with
the exact restart price. -/
theorem planarRestartUpper_classify (black : Bool) (x : StarPoint) (J : Finset StarPoint)
    (hJ : J ⊆ starPlanarNeighbors x) (hNe : J.Nonempty) (hCard : J.card ≤ 3) :
    ∃ shape turns : Fin 4,
      J = (starRepresentativeSites shape).image (fun p ↦ x + starQuarterTurn turns p) ∧
      planarRestartUpper black J = roundUp (starPrice black shape) := by
  let read (i : Fin 4) := x + starSpoke i
  let dirs := (Finset.univ : Finset (Fin 4)).filter fun i ↦ read i ∈ J
  have hRead : dirs.image read = J := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hi).2
    · intro hp
      obtain ⟨i, _, hp'⟩ := Finset.mem_image.mp (hJ hp)
      have hi : read i = p := hp'
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hp⟩, hi⟩
  have hReadInj : Function.Injective read := by
    intro i j h
    apply starSpoke_injective
    exact add_left_cancel h
  have hDirsSize : dirs.card = J.card := by
    rw [← hRead, Finset.card_image_of_injective _ hReadInj]
  have hDirsNe : dirs.Nonempty := Finset.card_pos.mp (hDirsSize.symm ▸ Finset.card_pos.mpr hNe)
  obtain ⟨shape, turns, hDirs⟩ := starSpokes_classify dirs hDirsNe (hDirsSize.trans_le hCard)
  have hShape : J = (starRepresentativeSites shape).image (fun p ↦ x + starQuarterTurn turns p) := by
    rw [← hRead, hDirs, starRepresentativeSites, Finset.image_image, Finset.image_image]
    simp only [Function.comp_def, read, starQuarterTurn_spoke]
  refine ⟨shape, turns, hShape, ?_⟩
  rw [hShape, ← planarRestartUpper_representative black shape]
  have hMotion : (starTurnAndTranslate turns x).apply = fun p ↦ x + starQuarterTurn turns p :=
    funext (starTurnAndTranslate_apply turns x)
  rw [← hMotion, planarRestartUpper_image_motion]

/-- Restart prices on the compact summary are unchanged by its recorded motion. -/
theorem PlanarCutSummary.restartUpper_map (s : PlanarCutSummary) (m : StarPlaneMotion) (black : Bool) :
    planarRestartUpper black (s.map m).endpoints = planarRestartUpper black s.endpoints := by
  rw [PlanarCutSummary.endpoints_map, planarRestartUpper_image_motion]

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

omit [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj] in
private theorem starTorus_recenter_sites (root : TorusVertex L L) (turns around shape : Fin 4) (x : StarPoint) :
    ((starRepresentativeSites shape).image (fun p ↦ x + starQuarterTurn around p)).image
        (starTorusChart root turns) =
      (starRepresentativeSites shape).image (starTorusChart (starTorusChart root turns x) (turns + around)) := by
  simp only [starRepresentativeSites, Finset.image_image, Function.comp_def]
  congr 1
  funext i
  rw [starTorusChart_add]
  change torusOffset (starTorusChart root turns x) (starQuarterTurn turns (starQuarterTurn around (starSpoke i))) =
    torusOffset (starTorusChart root turns x) (starQuarterTurn (turns + around) (starSpoke i))
  simp only [starQuarterTurn_spoke, add_assoc]

omit [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj] in
/-- The planar tariff and the actual oriented square geometry use the
same shape, and all actual receivers have the opposite center color. -/
theorem starTorus_planarRestart_classify (hEven : 2 ∣ L) (phase : ZMod 2) (receiver : Bool)
    (root : TorusVertex L L) (turns : Fin 4) (x : StarPoint) (J : Finset StarPoint)
    (hJ : J ⊆ starPlanarNeighbors x) (hNe : J.Nonempty) (hCard : J.card ≤ 3) :
    let y := starTorusChart root turns x
    let K := J.image (starTorusChart root turns)
    ∃ shape around : Fin 4,
      K = (starRepresentativeSites shape).image (starTorusChart y around) ∧
      planarRestartUpper receiver J = roundUp (starPrice receiver shape) ∧
      ∀ v ∈ K, checkerboardSevenBlack hEven phase v = !(checkerboardSevenBlack hEven phase y) := by
  intro y K
  obtain ⟨shape, around, hShape, hPrice⟩ := planarRestartUpper_classify receiver x J hJ hNe hCard
  have hK : K = (starRepresentativeSites shape).image (starTorusChart y (turns + around)) := by
    dsimp only [K, y]
    rw [hShape]
    exact starTorus_recenter_sites root turns around shape x
  refine ⟨shape, turns + around, hK, hPrice, ?_⟩
  intro v hv
  rw [hK] at hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact (starTorusChart_black hEven phase y (turns + around) (starSpoke i)).trans
    (starPlanarBlack_spoke _ _)

omit [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj] in
private theorem starTorus_restart_edges (y : TorusVertex L L) (around shape : Fin 4)
    (K : Finset (TorusVertex L L))
    (hK : K = (starRepresentativeSites shape).image (starTorusChart y around)) :
    K.image (fun v ↦ (v, y)) = (starRepresentativeEdges shape).image (starTorusEdgeChart y around) := by
  rw [hK, starRepresentativeSites, starRepresentativeEdges]
  simp only [Finset.image_image, Function.comp_def, starTorusEdgeChart, starTorusChart_zero]

/-- The transported planar choices are actual neighbors of the new center. -/
theorem starTorus_planarRestart_neighbors (hL : 3 ≤ L) (root : TorusVertex L L) (turns : Fin 4)
    (x : StarPoint) (J : Finset StarPoint) (hJ : J ⊆ starPlanarNeighbors x) :
    J.image (starTorusChart root turns) ⊆ (torusGraph L L).neighborFinset (starTorusChart root turns x) := by
  rw [starTorus_image_neighbors hL root turns x]
  exact Finset.image_subset_image hJ

/-- The isolated restart has the canonical oriented cut and the tariff
indexed by the actual receivers' color, with the even-seam coloring. -/
theorem starTorus_planarRestart_isolated (hL : 3 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (root : TorusVertex L L) (turns : Fin 4) (x : StarPoint) (J : Finset StarPoint)
    (hJ : J ⊆ starPlanarNeighbors x) (hNe : J.Nonempty) (hCard : J.card ≤ 3) :
    let black := checkerboardSevenBlack hEven phase
    let y := starTorusChart root turns x
    let K := J.image (starTorusChart root turns)
    let isolated := Cut.isolatedStar y K (starTorus_planarRestart_neighbors hL root turns x J hJ)
    ∃ shape around : Fin 4,
      isolated.removed = {y} ∧
      isolated.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart y around) ∧
      planarRestartUpper (!(starPlanarBlack (black root) x)) J = roundUp (starPrice (!(black y)) shape) ∧
      ∀ v ∈ K, black v = !(black y) := by
  intro black y K isolated
  obtain ⟨shape, around, hShape, hPrice, hColor⟩ := starTorus_planarRestart_classify hEven phase
    (!(black y)) root turns x J hJ hNe hCard
  refine ⟨shape, around, rfl, starTorus_restart_edges y around shape K hShape, ?_, hColor⟩
  dsimp only [black, y] at hPrice ⊢
  rw [← starTorusChart_black hEven phase root turns x]
  exact hPrice

/-- An all-black compact frontier inherits a common deleted parent from
the actual cut invariant. Forgetting all other deletions gives precisely
the isolated star whose black tariff the checker uses. -/
theorem starTorus_planarBlackStarStop_relaxation {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (E : Finset (StarPoint × StarPoint))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (hBlack : ∀ p ∈ E.image Prod.fst, starPlanarBlack (checkerboardSevenBlack hEven phase root) p = true)
    (hNe : (E.image Prod.fst).Nonempty) (hCard : (E.image Prod.fst).card ≤ 3) :
    let black := checkerboardSevenBlack hEven phase
    let chart := starTorusChart root turns
    let J := E.image Prod.fst
    let K := J.image chart
    ∃ x : StarPoint, ∃ shape around : Fin 4,
      ∃ hNeighbors : K ⊆ (torusGraph L L).neighborFinset (chart x),
        c.Relaxation (Cut.isolatedStar (chart x) K hNeighbors) ∧
        c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart (chart x) around) ∧
        !(black (chart x)) = true ∧
        planarRestartUpper true J = roundUp (starPrice true shape) := by
  intro black chart J K
  obtain ⟨v, hv⟩ := hNe
  obtain ⟨centerEdge, hCenterEdge, _⟩ := Finset.mem_image.mp hv
  let x := centerEdge.2
  have hActual (e : StarPoint × StarPoint) (he : e ∈ E) : starTorusEdgeChart root turns e ∈ c.selected := by
    rw [hSelected]
    exact Finset.mem_image_of_mem _ he
  have hBlackActual (e : StarPoint × StarPoint) (he : e ∈ E) :
      (starTorusEdgeChart root turns e) ∈ c.blackSelected black := by
    refine Cut.mem_blackSelected.mpr ⟨hActual e he, ?_⟩
    change checkerboardSevenBlack hEven phase (starTorusChart root turns e.1) = true
    rw [starTorusChart_black]
    exact hBlack _ (Finset.mem_image_of_mem _ he)
  have hCommon (e : StarPoint × StarPoint) (he : e ∈ E) : e.2 = x := by
    have hParent := hStar.2 _ (hBlackActual e he) _ (hBlackActual centerEdge hCenterEdge)
    exact starTorusChart_injOn (by omega) root turns (hE e he).2 (hE centerEdge hCenterEdge).2 hParent
  have hJ : J ⊆ starPlanarNeighbors x := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    have hAdj := (c.valid _ (hActual e he)).1
    change (torusGraph L L).Adj (chart e.1) (chart e.2) at hAdj
    rw [hCommon e he] at hAdj
    have hBig : inOffsetBox (r + 1) e.1 := by
      have hpBox := (hE e he).1
      exact ⟨hpBox.1.trans (by omega), hpBox.2.trans (by omega)⟩
    exact (mem_starPlanarNeighbors_iff x e.1).mpr
      ((starTorusChart_adj_iff hL root turns (hE centerEdge hCenterEdge).2 hBig).mp hAdj.symm)
  have hEForm : E = J.image (fun p ↦ (p, x)) := by
    ext e
    constructor
    · intro he
      exact Finset.mem_image.mpr ⟨e.1, Finset.mem_image_of_mem _ he, Prod.ext rfl (hCommon e he).symm⟩
    · intro he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨f, hf, fp⟩ := Finset.mem_image.mp hp
      have heq : (p, x) = f := Prod.ext fp.symm (hCommon f hf).symm
      rwa [heq]
  have hActualEdges : c.selected = K.image (fun p ↦ (p, chart x)) := by
    calc
      c.selected = (J.image (fun p ↦ (p, x))).image (starTorusEdgeChart root turns) :=
        hSelected.trans (congrArg (Finset.image (starTorusEdgeChart root turns)) hEForm)
      _ = K.image (fun p ↦ (p, chart x)) := by
        dsimp only [K]
        simp only [Finset.image_image, Function.comp_def, starTorusEdgeChart, chart]
  have hParentRemoved : chart x ∈ c.removed := (c.valid _ (hActual centerEdge hCenterEdge)).2.2
  have hNeighbors := starTorus_planarRestart_neighbors (by omega) root turns x J hJ
  obtain ⟨shape, around, hShape, hPrice, hColors⟩ := starTorus_planarRestart_classify
    hEven phase true root turns x J hJ ⟨v, hv⟩ hCard
  have hReceiver : !(black (chart x)) = true := by
    have hvColor := hColors (chart v) (Finset.mem_image_of_mem _ hv)
    have hvBlack : black (chart v) = true := (starTorusChart_black hEven phase root turns v).trans (hBlack v hv)
    exact hvColor.symm.trans hvBlack
  exact ⟨x, shape, around, hNeighbors, ⟨Finset.singleton_subset_iff.mpr hParentRemoved, hActualEdges.symm⟩,
    hActualEdges.trans (starTorus_restart_edges _ _ _ _ hShape), hReceiver, hPrice⟩

namespace PlanarWitnessNode

/-- A checked restart charges the new receiver set only, provided the
matrix branch retains no old spectators. -/
theorem checkChild_starRestart_iff (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (J : Finset StarPoint) (keep : Bool) (upper : ℕ) :
    node.checkChild black lookup J keep .starRestart = some upper ↔
      J.card ≤ 3 ∧ (keep = false ∨ node.header.cut.spectators node.root = ∅) ∧
        planarRestartUpper (!(black node.root)) J = upper := by
  change (if J.card ≤ 3 ∧ (keep = false ∨ node.header.cut.spectators node.root = ∅) then
    some (planarRestartUpper (!(black node.root)) J) else none) = some upper ↔ _
  split
  · rename_i h
    exact ⟨fun he ↦ ⟨h.1, h.2, Option.some.inj he⟩, fun he ↦ congrArg some he.2.2⟩
  · rename_i h
    constructor
    · intro he
      cases he
    · intro he
      exact (h ⟨he.1, he.2.1⟩).elim

/-- The compact black-star rule checks the distinct receivers, one leg
per receiver, and their common black tariff. -/
theorem checkChild_blackStarStop_iff (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (J : Finset StarPoint) (keep trim : Bool) (upper : ℕ) :
    let child := node.child J keep
    let s := if trim then child.trim else child
    node.checkChild black lookup J keep (.blackStarStop trim) = some upper ↔
      s.endpoints.card ≤ 3 ∧ s.selectedLegs.card = s.endpoints.card ∧
        (∀ y ∈ s.endpoints, black y = true) ∧ planarRestartUpper true s.endpoints = upper := by
  intro child s
  change (if s.endpoints.card ≤ 3 ∧ s.selectedLegs.card = s.endpoints.card ∧
      (∀ y ∈ s.endpoints, black y = true) then some (planarRestartUpper true s.endpoints) else none) = some upper ↔ _
  split
  · rename_i h
    exact ⟨fun he ↦ ⟨h.1, h.2.1, h.2.2, Option.some.inj he⟩, fun he ↦ congrArg some he.2.2.2⟩
  · rename_i h
    constructor
    · intro he
      cases he
    · intro he
      exact (h ⟨he.1, he.2.1, he.2.2.1⟩).elim

end PlanarWitnessNode

/-- A certified planar restart implements the same actual child and
isolated star, including the zero-price empty input case. -/
theorem starTorus_checkedRestart_relaxation {r : ℕ} (hL : 2 * (r + 1) < L)
    (hEven : 2 ∣ L) (phase : ZMod 2)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p)
    (node : PlanarWitnessNode) (hSummary : node.header.cut = PlanarCutSummary.ofEdges R E)
    (hx : inOffsetBox r node.root) (lookup : ℕ → Option PlanarWitnessHeader)
    (J : Finset StarPoint) (hJ : J ⊆ node.header.cut.fresh node.root) (keep : Bool) (upper : ℕ)
    (hChecked : node.checkChild (starPlanarBlack (checkerboardSevenBlack hEven phase root)) lookup
      J keep .starRestart = some upper) :
    let y := starTorusChart root turns node.root
    let K := J.image (starTorusChart root turns)
    ∃ hActual : K ⊆ c.freshNeighbors y, ∃ hNeighbors : K ⊆ (torusGraph L L).neighborFinset y,
      let isolated := Cut.isolatedStar y K hNeighbors
      (c.eraseRoot y K hActual keep).Relaxation isolated ∧
      (J = ∅ → upper = 0) ∧
      (J.Nonempty → ∃ shape around : Fin 4,
        isolated.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart y around) ∧
        upper = roundUp (starPrice (!(checkerboardSevenBlack hEven phase y)) shape) ∧
        ∀ v ∈ K, checkerboardSevenBlack hEven phase v = !(checkerboardSevenBlack hEven phase y)) := by
  intro y K
  obtain ⟨hCard, hKeep, hPrice⟩ :=
    (node.checkChild_starRestart_iff (starPlanarBlack (checkerboardSevenBlack hEven phase root)) lookup J keep upper).mp
      hChecked
  have hFresh : J ⊆ starPlanarFresh R node.root := by
    rw [hSummary] at hJ
    exact hJ
  have hActual : K ⊆ c.freshNeighbors y := by
    dsimp only [y, K]
    rw [starTorus_fresh_transport hL root turns node.root hx c R hRemoved hR]
    exact Finset.image_subset_image hFresh
  have hJNeighbors : J ⊆ starPlanarNeighbors node.root := fun _ hp ↦ (Finset.mem_sdiff.mp (hFresh hp)).1
  have hNeighbors := starTorus_planarRestart_neighbors (by omega) root turns node.root J hJNeighbors
  have hOld : (if keep then c.selected.filter (fun e ↦ e.1 ≠ y) else ∅) = ∅ := by
    rcases hKeep with hFalse | hEmpty
    · simp [hFalse]
    cases keep
    · rfl
    · change c.selected.filter (fun e ↦ e.1 ≠ y) = ∅
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he, hUnequal⟩ := Finset.mem_filter.mp he
      rw [hSelected] at he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      apply hUnequal
      have hpRoot : p.1 = node.root := by
        by_contra hpNe
        have hMem : p.1 ∈ node.header.cut.spectators node.root := by
          apply Finset.mem_erase.mpr
          refine ⟨hpNe, ?_⟩
          rw [hSummary, PlanarCutSummary.endpoints_ofEdges]
          exact Finset.mem_image_of_mem _ hp
        rw [hEmpty] at hMem
        exact Finset.notMem_empty _ hMem
      exact congrArg (starTorusChart root turns) hpRoot
  refine ⟨hActual, hNeighbors, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  · change K.image (fun v ↦ (v, y)) =
      (if keep then c.selected.filter (fun e ↦ e.1 ≠ y) else ∅) ∪ K.image (fun v ↦ (v, y))
    rw [hOld, Finset.empty_union]
  · intro hEmpty
    rw [hEmpty] at hPrice
    simpa [planarRestartUpper] using hPrice.symm
  · intro hNe
    obtain ⟨shape, around, _, hShape, hValue, hColor⟩ :=
      starTorus_planarRestart_isolated (by omega) hEven phase root turns node.root J hJNeighbors hNe hCard
    exact ⟨shape, around, hShape, hPrice.symm.trans hValue, hColor⟩

end PEPSProofs.ReadoutBorn.CheckerboardStar
