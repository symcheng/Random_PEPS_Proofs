import PEPSProofs.CheckerboardStarPlanarWitnessTable
import PEPSProofs.CheckerboardStarTrimPrices
import PEPSProofs.CheckerboardStarTorusApply

/-! A checked normalized reference supplies the next oriented torus cut
in the original chart. Its shorter horizon pays for the increase in the
offset radius. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

namespace PlanarCutSummary

theorem validDeletion_map (s : PlanarCutSummary) (m : StarPlaneMotion)
    (hm : m.PreservesColor) (centerBlack : Bool) (x : StarPoint)
    (kind : PlanarDeletionKind) :
    s.ValidDeletion (starPlanarBlack centerBlack) x kind →
      (s.map m).ValidDeletion (starPlanarBlack centerBlack) (m.apply x) kind := by
  rintro ⟨hx, hPriority, hKind⟩
  have hSpectators : (s.map m).spectators (m.apply x) = (s.spectators x).image m.apply := by
    rw [spectators, endpoints_map, ← Finset.image_erase m.leftInverse.injective]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [endpoints_map]
    exact Finset.mem_image_of_mem _ hx
  · rw [m.black_eq hm centerBlack, endpoints_map, Finset.forall_mem_image]
    simp only [m.black_eq hm centerBlack]
    exact hPriority
  · cases kind <;>
      simpa only [fresh_map, hSpectators, Finset.image_eq_empty, Finset.image_nonempty] using hKind

end PlanarCutSummary

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]

/-- Follow a checked reference using the original torus chart. The
represented child keeps the actual oriented edges and can forget sites
from the untrimmed deletion. The referenced row has enough depth left
to stay inside the parent's total offset budget. -/
theorem starTorus_checkedReference_child {r : ℕ} (hL : 2 * (r + 2) < L)
    (hEven : 2 ∣ L) (phase : ZMod 2) (root : TorusVertex L L) (turns : Fin 4)
    (c : Cut (torusGraph L L)) (R : Finset StarPoint) (E : Finset (StarPoint × StarPoint))
    (hRemoved : c.removed = R.image (starTorusChart root turns))
    (hSelected : c.selected = E.image (starTorusEdgeChart root turns))
    (hR : ∀ p ∈ R, inOffsetBox r p) (hE : ∀ e ∈ E, inOffsetBox r e.1 ∧ inOffsetBox r e.2)
    (hStar : c.BlackStar (checkerboardSevenBlack hEven phase))
    (table : PlanarWitnessTable)
    (hBlocks : ∀ i < table.blocks.size,
      table.checkBlock (starPlanarBlack (checkerboardSevenBlack hEven phase root)) i = true)
    (node : PlanarWitnessNode) (frame : StarPlaneMotion) (hFrame : frame.PreservesColor)
    (hSummary : node.header.cut.map frame = (PlanarCutSummary.ofEdges R E).trim)
    (hValid : node.header.cut.ValidDeletion (starPlanarBlack (checkerboardSevenBlack hEven phase root))
      node.root node.deletion)
    (J : Finset StarPoint) (hJ : J ⊆ node.header.cut.fresh node.root)
    (keep : Bool) (motion : StarPlaneMotion) {index upper : ℕ}
    (hChecked : node.checkChild (starPlanarBlack (checkerboardSevenBlack hEven phase root))
      table.lookup J keep (.reference index motion) = some upper) :
    let black := checkerboardSevenBlack hEven phase
    let chart := starTorusChart root turns
    let x := frame.apply node.root
    let inputs := J.image frame.apply
    let K := inputs.image chart
    let nextR := insert x (starPlanarTrim R E)
    let nextE := starPlanarChildEdges E x inputs keep
    let nextFrame := frame.comp motion.inverse
    chart x ∈ c.selected.image Prod.fst ∧
    ∃ (hActual : K ⊆ c.freshNeighbors (chart x)) (hInput : K ⊆ c.trimForStar.freshNeighbors (chart x)),
      let child := c.trimForStar.eraseRoot (chart x) K hInput keep
      (c.eraseRoot (chart x) K hActual keep).Relaxation child ∧
      child.BlackStar black ∧ child.removed = nextR.image chart ∧
      child.selected = nextE.image (starTorusEdgeChart root turns) ∧
      (∀ p ∈ nextR, inOffsetBox (r + 1) p) ∧
      (∀ e ∈ nextE, inOffsetBox (r + 1) e.1 ∧ inOffsetBox (r + 1) e.2) ∧
      ∃ other, table.node? index = some other ∧
        other.check (starPlanarBlack (black root)) table.lookup = true ∧
        (r + 1) + other.header.depth ≤ r + node.header.depth ∧
        other.header.upper = upper ∧
        other.header.scalarAllowance = (if keep then 2 else node.header.scalarAllowance - 1) ∧
        nextFrame.PreservesColor ∧
        (∀ p, black (chart (nextFrame.apply p)) = starPlanarBlack (black root) p) ∧
        other.header.cut.map nextFrame = (PlanarCutSummary.ofEdges nextR nextE).trim := by
  intro black chart x inputs K nextR nextE nextFrame
  have hValidMoved := node.header.cut.validDeletion_map frame hFrame (black root) node.root node.deletion hValid
  rw [hSummary, PlanarCutSummary.trim_ofEdges] at hValidMoved
  have hx : x ∈ E.image Prod.fst := by
    simpa only [PlanarCutSummary.endpoints_ofEdges] using hValidMoved.1
  have hInputs : inputs ⊆ starPlanarFresh (starPlanarTrim R E) x := by
    have hImage : inputs ⊆ (node.header.cut.fresh node.root).image frame.apply :=
      Finset.image_subset_image hJ
    rw [← PlanarCutSummary.fresh_map, hSummary, PlanarCutSummary.trim_ofEdges] at hImage
    exact hImage
  obtain ⟨hRoot, hInput, _, _, _, hChildR, hChildE, hRbox, hEbox, _⟩ :=
    starTorus_apply_planar_child hL root turns x c R E hRemoved hSelected hR hE hx inputs hInputs keep
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hRoot
  have hxy : (chart x, e.2) ∈ c.selected := (Prod.ext heq rfl : e = (chart x, e.2)) ▸ he
  have hActual : K ⊆ c.freshNeighbors (chart x) := by
    rw [← c.freshNeighbors_trimForStar hxy]
    exact hInput
  have hNoCenter (f : StarPoint × StarPoint) (hf : f ∈ E) : f.2 ≠ x := by
    intro heq
    have hfOld : starTorusEdgeChart root turns f ∈ c.selected :=
      hSelected ▸ (Finset.mem_image_of_mem _ hf)
    have hfParent : chart f.2 ∈ c.removed := (c.valid _ hfOld).2.2
    exact (c.valid _ hxy).2.1 (heq ▸ hfParent)
  have hMovedChild : (node.child J keep).map frame = PlanarCutSummary.ofEdges nextR nextE := by
    unfold PlanarWitnessNode.child
    rw [← PlanarCutSummary.eraseRoot_map, hSummary, PlanarCutSummary.trim_ofEdges]
    exact PlanarCutSummary.eraseRoot_ofEdges _ _ _ _ _ hNoCenter
  obtain ⟨other, hNode, hCheck, hDecrease, hUpper, hNextFrame, hFrameCut⟩ :=
    table.checked_reference_in_frame (starPlanarBlack (black root)) hBlocks node J keep motion frame hFrame hChecked
  have hAllowance : other.header.scalarAllowance = (if keep then 2 else node.header.scalarAllowance - 1) := by
    obtain ⟨referenced, hReferenced, hReference, _, _⟩ :=
      table.checked_of_reference (starPlanarBlack (black root)) hBlocks node J keep motion hChecked
    rw [hNode] at hReferenced
    cases hReferenced
    exact hReference.2.2.2.2
  have hPriority (f : TorusVertex L L × TorusVertex L L) (hf : f ∈ c.trimForStar.blackSelected black) :
      black (chart x) = true := by
    rcases hValidMoved.2.1 with hBlack | hAllWhite
    · exact (starTorusChart_black hEven phase root turns x).trans hBlack
    · obtain ⟨hfSelected, hfBlack⟩ := Cut.mem_blackSelected.mp hf
      change f ∈ c.selected at hfSelected
      rw [hSelected] at hfSelected
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hfSelected
      have hgEnd : g.1 ∈ (PlanarCutSummary.ofEdges (starPlanarTrim R E) E).endpoints :=
        (PlanarCutSummary.endpoints_ofEdges _ _).symm ▸ Finset.mem_image_of_mem _ hg
      have hWhite := (starTorusChart_black hEven phase root turns g.1).trans (hAllWhite g.1 hgEnd)
      exact (Bool.false_ne_true (hWhite.symm.trans hfBlack)).elim
  have hPos : 0 < (c.trimForStar.selectedAt (chart x)).card :=
    Finset.card_pos.mpr ⟨e.2, Cut.mem_selectedAt.mpr hxy⟩
  have hDegree : (torusGraph L L).degree (chart x) ≤ 4 := by
    change ((torusGraph L L).neighborFinset (chart x)).card ≤ 4
    rw [starTorus_neighborFinset (by omega) (chart x)]
    exact Finset.card_image_le.trans (by simp)
  have hTrimStar : c.trimForStar.BlackStar black := hStar
  have hChildStar := c.trimForStar.blackStar_eraseRoot black hTrimStar
    (fun {_ _} h ↦ checkerboardSevenBlack_adj hEven phase h) (chart x) hPos hDegree hPriority K hInput keep
  refine ⟨hRoot, hActual, hInput, c.trimForStar_relaxation.eraseRoot _ _ hActual keep,
    hChildStar, hChildR, hChildE, hRbox, hEbox, other, hNode, hCheck, by omega, hUpper,
    hAllowance, hNextFrame, ?_, ?_⟩
  · intro p
    exact (starTorusChart_black hEven phase root turns (nextFrame.apply p)).trans
      (nextFrame.black_eq hNextFrame (black root) p)
  · rw [hFrameCut, ← PlanarCutSummary.trim_map, hMovedChild]

end PEPSProofs.ReadoutBorn.CheckerboardStar
