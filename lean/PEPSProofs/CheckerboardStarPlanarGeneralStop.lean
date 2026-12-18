import PEPSProofs.CheckerboardStarPlanarWitnessSound
import PEPSProofs.CheckerboardStarPlanarWitnessMotion
import PEPSProofs.CheckerboardStarTrimPrices
import PEPSProofs.CheckerboardStarTorusApply
import PEPSProofs.CheckerboardStarTorusColor

/-! A checked general stopping price is the upper grid cell of the
actual untrimmed torus child. The optional trim at the child and the
trim before the deletion both preserve this cell. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

namespace PlanarWitnessNode

/-- The general stopping check returns the exact compact price and
checks the allowed number of black receivers. -/
theorem checkChild_generalStop_iff (node : PlanarWitnessNode) (black : StarPoint → Bool)
    (lookup : ℕ → Option PlanarWitnessHeader) (J : Finset StarPoint) (keep trim : Bool) (upper : ℕ) :
    let child := node.child J keep
    let s := if trim then child.trim else child
    node.checkChild black lookup J keep (.generalStop trim) = some upper ↔
      (s.endpoints.filter fun y ↦ black y = true).card ≤ 3 ∧ s.generalUpper black = upper := by
  intro child s
  change (if (s.endpoints.filter fun y ↦ black y = true).card ≤ 3 then some (s.generalUpper black) else none) =
    some upper ↔ _
  split
  · rename_i h
    exact ⟨fun he ↦ ⟨h, Option.some.inj he⟩, fun he ↦ congrArg some he.2⟩
  · rename_i h
    constructor
    · intro he
      cases he
    · intro he
      exact (h he.1).elim

end PlanarWitnessNode

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

omit [DecidableRel (torusGraph L L).Adj] in
private theorem starTorus_generalStop_legalEdges {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (root : TorusVertex L L) (turns : Fin 4) (c : Cut (torusGraph L L))
    (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2) :
    ∀ e ∈ E, e.2 ∈ starPlanarNeighbors e.1 ∧ e.2 ∈ R := by
  intro e he
  have hActual : starTorusEdgeChart root turns e ∈ c.selected := by
    rw [hSelected]
    exact Finset.mem_image_of_mem _ he
  have hValid := c.valid _ hActual
  have hBig : inOffsetBox (r + 1) e.2 :=
    ⟨(hE e he).2.1.trans (by omega), (hE e he).2.2.trans (by omega)⟩
  have hNeighbor := (starTorusChart_adj_iff hL root turns (hE e he).1 hBig).mp hValid.1
  have hParent := hValid.2.2
  rw [hRemoved] at hParent
  obtain ⟨p, hp, hpImage⟩ := Finset.mem_image.mp hParent
  have hEq : p = e.2 := starTorusChart_injOn (by omega) root turns (hR p hp) (hE e he).2 hpImage
  exact ⟨(mem_starPlanarNeighbors_iff e.1 e.2).mpr hNeighbor, hEq ▸ hp⟩

/-- The general stop on the oriented torus cut equals its compact
evaluator with the actual checkerboard colors. -/
theorem starTorus_generalStopUpper_of_summary {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase)) :
    generalStopUpper c (checkerboardSevenBlack hEven phase) =
      (PlanarCutSummary.ofEdges R E).generalUpper (starPlanarBlack (checkerboardSevenBlack hEven phase root)) := by
  rw [PlanarCutSummary.generalUpper_ofEdges R E _
    (starTorus_generalStop_legalEdges hL root turns c R E hRemoved hSelected hR hE)]
  exact starTorus_generalStopUpper_transport hL root turns c R E hRemoved hSelected hR hE _ _
    (fun p _ ↦ starTorusChart_black hEven phase root turns p) hStar

/-- The optional trim chosen for a general stop has no effect on the
untrimmed cut's exact integer price. -/
theorem starTorus_generalStopUpper_of_summary_trim {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase)) (trim : Bool) :
    let s := PlanarCutSummary.ofEdges R E
    generalStopUpper c (checkerboardSevenBlack hEven phase) =
      (if trim then s.trim else s).generalUpper (starPlanarBlack (checkerboardSevenBlack hEven phase root)) := by
  intro s
  cases trim
  · exact starTorus_generalStopUpper_of_summary hL hEven phase root turns c R E hRemoved hSelected hR hE hStar
  · have hTrim := starTorus_trim_transport hL root turns c R E hRemoved hSelected hR
      (fun e he ↦ (hE e he).1)
    have hTrimR : ∀ p ∈ starPlanarTrim R E, inOffsetBox r p := by
      classical
      exact fun p hp ↦ hR p (Finset.filter_subset _ _ hp)
    have hTrimStar : c.trimForStar.BlackStar (checkerboardSevenBlack hEven phase) := hStar
    have hValue := starTorus_generalStopUpper_of_summary hL hEven phase root turns c.trimForStar
      (starPlanarTrim R E) E hTrim.1 hTrim.2 hTrimR hE hTrimStar
    change generalStopUpper c (checkerboardSevenBlack hEven phase) =
      (PlanarCutSummary.ofEdges R E).trim.generalUpper (starPlanarBlack (checkerboardSevenBlack hEven phase root))
    rw [PlanarCutSummary.trim_ofEdges, ← generalStopUpper_trimForStar c (checkerboardSevenBlack hEven phase)]
    exact hValue

/-- A checked general-stop entry supplies the integer price and hence
the real general-charge bound for the represented torus child. -/
theorem starTorus_checkedGeneralStop_of_child {r : ℕ} (hL : 2 * r + 3 ≤ L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (node : PlanarWitnessNode) (lookup : ℕ → Option PlanarWitnessHeader)
    (J : Finset StarPoint) (keep trim : Bool) (upper : ℕ)
    (hSummary : node.child J keep = PlanarCutSummary.ofEdges R E)
    (hChecked : node.checkChild (starPlanarBlack (checkerboardSevenBlack hEven phase root)) lookup
      J keep (.generalStop trim) = some upper) :
    generalStopUpper c (checkerboardSevenBlack hEven phase) = upper ∧
      (generalStopPrice c (checkerboardSevenBlack hEven phase) : ℝ) ≤ realGrid upper := by
  have hPrice := ((node.checkChild_generalStop_iff _ lookup J keep trim upper).mp hChecked).2
  rw [hSummary] at hPrice
  have hUpper := (starTorus_generalStopUpper_of_summary_trim hL hEven phase root turns c R E
    hRemoved hSelected hR hE hStar trim).trans hPrice
  exact ⟨hUpper, hUpper ▸ generalStopPrice_le_realGrid c (checkerboardSevenBlack hEven phase)⟩

/-- A ledger's checked stop on a branch from the trimmed parent certifies
the same upper grid cell and real charge on the untrimmed actual branch. -/
theorem starTorus_checkedGeneralStop_untrimmedChild {r : ℕ} (hL : 2 * (r + 2) < L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (node : PlanarWitnessNode) (lookup : ℕ → Option PlanarWitnessHeader)
    (hSummary : node.header.cut = (PlanarCutSummary.ofEdges R E).trim)
    (hValid : node.header.cut.ValidDeletion (starPlanarBlack (checkerboardSevenBlack hEven phase root))
      node.root node.deletion)
    (J : Finset StarPoint) (hJ : J ⊆ node.header.cut.fresh node.root)
    (keep trim : Bool) (upper : ℕ)
    (hChecked : node.checkChild (starPlanarBlack (checkerboardSevenBlack hEven phase root)) lookup
      J keep (.generalStop trim) = some upper) :
    let black := checkerboardSevenBlack hEven phase
    let y := starTorusChart root turns node.root
    let K := J.image (starTorusChart root turns)
    ∃ hActual : K ⊆ c.freshNeighbors y,
      let child := c.eraseRoot y K hActual keep
      child.BlackStar black ∧ generalStopUpper child black = upper ∧
        (generalStopPrice child black : ℝ) ≤ realGrid upper := by
  intro black y K
  have hx : node.root ∈ E.image Prod.fst := by
    have hh := hValid.1
    rw [hSummary, PlanarCutSummary.trim_ofEdges, PlanarCutSummary.endpoints_ofEdges] at hh
    exact hh
  have hK : J ⊆ starPlanarFresh (starPlanarTrim R E) node.root := by
    rw [hSummary, PlanarCutSummary.trim_ofEdges] at hJ
    exact hJ
  obtain ⟨hRoot, hInput, _, _, _, hChildR, hChildE, hRBox, hEBox, _⟩ :=
    starTorus_apply_planar_child hL root turns node.root c R E hRemoved hSelected hR hE hx J hK keep
  have hRootEdge : ∃ z, (y, z) ∈ c.selected := by
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hRoot
    exact ⟨e.2, (Prod.ext heq rfl : e = (y, e.2)) ▸ he⟩
  obtain ⟨z, hxy⟩ := hRootEdge
  have hActual : K ⊆ c.freshNeighbors y := by
    have h : K ⊆ c.trimForStar.freshNeighbors y := hInput
    rwa [c.freshNeighbors_trimForStar hxy] at h
  have hNoCenter (e : StarPoint × StarPoint) (he : e ∈ E) : e.2 ≠ node.root := by
    intro hEq
    have hOld : starTorusEdgeChart root turns e ∈ c.selected := by
      rw [hSelected]
      exact Finset.mem_image_of_mem _ he
    have hParent : starTorusChart root turns e.2 ∈ c.removed := (c.valid _ hOld).2.2
    rw [hEq] at hParent
    exact (c.valid _ hxy).2.1 hParent
  have hChildSummary : node.child J keep = PlanarCutSummary.ofEdges
      (insert node.root (starPlanarTrim R E)) (starPlanarChildEdges E node.root J keep) := by
    unfold PlanarWitnessNode.child
    rw [hSummary, PlanarCutSummary.trim_ofEdges, PlanarCutSummary.eraseRoot_ofEdges _ _ _ _ _ hNoCenter]
  have hTrimStar : c.trimForStar.BlackStar black := hStar
  have hPriority (e : TorusVertex L L × TorusVertex L L) (he : e ∈ c.trimForStar.blackSelected black) :
      black y = true := by
    rcases hValid.2.1 with hBlack | hWhite
    · exact (starTorusChart_black hEven phase root turns node.root).trans hBlack
    · obtain ⟨heSel, heBlack⟩ := Cut.mem_blackSelected.mp he
      change e ∈ c.selected at heSel
      rw [hSelected] at heSel
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp heSel
      have hMem : f.1 ∈ node.header.cut.endpoints := by
        rw [hSummary, PlanarCutSummary.trim_ofEdges, PlanarCutSummary.endpoints_ofEdges]
        exact Finset.mem_image_of_mem _ hf
      have hFalse : black (starTorusChart root turns f.1) = false :=
        (starTorusChart_black hEven phase root turns f.1).trans (hWhite f.1 hMem)
      change black (starTorusChart root turns f.1) = true at heBlack
      exact (Bool.false_ne_true (hFalse.symm.trans heBlack)).elim
  have hPos : 0 < (c.trimForStar.selectedAt y).card :=
    Finset.card_pos.mpr ⟨z, Cut.mem_selectedAt.mpr hxy⟩
  have hDegree : (torusGraph L L).degree y ≤ 4 := by
    change ((torusGraph L L).neighborFinset y).card ≤ 4
    rw [starTorus_neighborFinset (by omega) y]
    exact Finset.card_image_le.trans (by simp)
  have hChildStar := c.trimForStar.blackStar_eraseRoot black hTrimStar
    (fun {_ _} h ↦ checkerboardSevenBlack_adj hEven phase h) y hPos hDegree hPriority K hInput keep
  have hStop := starTorus_checkedGeneralStop_of_child (r := r + 1) (by omega)
    hEven phase root turns (c.trimForStar.eraseRoot y K hInput keep)
    (insert node.root (starPlanarTrim R E)) (starPlanarChildEdges E node.root J keep)
    hChildR hChildE hRBox hEBox hChildStar node lookup J keep trim upper hChildSummary hChecked
  have hUpper : generalStopUpper (c.eraseRoot y K hActual keep) black = upper :=
    (generalStopUpper_eraseRoot_trimForStar c black hxy K hActual hInput keep).symm.trans hStop.1
  exact ⟨hActual, hChildStar, hUpper, hUpper ▸ generalStopPrice_le_realGrid (c.eraseRoot y K hActual keep) black⟩

/-- A checked stop on a moved child uses the same price as the child
in the original chart, with either choice of trim. -/
theorem PlanarWitnessNode.checkedGeneralStop_price_of_motion
    (node : PlanarWitnessNode) (lookup : ℕ → Option PlanarWitnessHeader)
    (centerBlack : Bool) (J : Finset StarPoint) (keep trim : Bool) (upper : ℕ)
    (s : PlanarCutSummary) (m : StarPlaneMotion) (hMotion : m.PreservesColor)
    (hSummary : node.child J keep = s.map m)
    (hChecked : node.checkChild (starPlanarBlack centerBlack) lookup J keep (.generalStop trim) = some upper) :
    (if trim then s.trim else s).generalUpper (starPlanarBlack centerBlack) = upper := by
  have hPrice := ((node.checkChild_generalStop_iff _ lookup J keep trim upper).mp hChecked).2
  rw [hSummary] at hPrice
  cases trim
  · change (s.map m).generalUpper (starPlanarBlack centerBlack) = upper at hPrice
    rwa [PlanarCutSummary.generalUpper_map s m hMotion centerBlack] at hPrice
  · change (s.map m).trim.generalUpper (starPlanarBlack centerBlack) = upper at hPrice
    rwa [PlanarCutSummary.trim_map, PlanarCutSummary.generalUpper_map _ m hMotion centerBlack] at hPrice

end PEPSProofs.ReadoutBorn.CheckerboardStar
