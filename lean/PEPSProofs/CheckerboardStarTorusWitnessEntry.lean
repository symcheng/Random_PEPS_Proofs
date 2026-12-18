import PEPSProofs.CheckerboardStarTorusWitnessRecursion

/-! Start a finite witness on an actual isolated star. The stencil's
radius of one and the maximum of ten deletions fit in the same torus
chart on every square side of length at least twenty-five. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

/-- A complete checked witness for one of the four canonical shapes.
The table coloring uses the center color, while the price is indexed by
the opposite receiver color. -/
structure IsolatedStarWitness (centerBlack : Bool) (shape : Fin 4) where
  table : PlanarWitnessTable
  blocksChecked : ∀ i < table.blocks.size, table.checkBlock (starPlanarBlack centerBlack) i = true
  index : ℕ
  node : PlanarWitnessNode
  nodeAtIndex : table.node? index = some node
  frame : StarPlaneMotion
  preservesColor : frame.PreservesColor
  canonicalCut : node.header.cut.map frame = PlanarCutSummary.ofEdges {0} (starRepresentativeEdges shape)
  horizon : node.header.depth ≤ 10
  strictPrice : node.header.upper < roundDown (starPrice (!centerBlack) shape)

private theorem canonicalStar_trim (shape : Fin 4) :
    (PlanarCutSummary.ofEdges {0} (starRepresentativeEdges shape)).trim =
      PlanarCutSummary.ofEdges {0} (starRepresentativeEdges shape) := by
  fin_cases shape <;> decide +kernel

private theorem starPrice_nonneg (black : Bool) (shape : Fin 4) : 0 ≤ starPrice black shape := by
  cases black <;> fin_cases shape <;> decide +kernel

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

/-- Any actual isolated proper star has a canonical orientation. The
checked root for that shape pays strictly less than its receiver-color
tariff, given the actual normalized one-site and smaller-distance
stopping inequalities. -/
theorem starTorus_checkedIsolatedStar_bound (hSize : 25 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (root : TorusVertex L L) (c : Cut (torusGraph L L)) (hCenter : c.removed = {root})
    (hNonempty : c.selected.Nonempty) (hCard : c.selected.card ≤ 3)
    (error : ℕ → Cut (torusGraph L L) → ℝ) (distance : ℕ)
    (hNonneg : ∀ k a, 0 ≤ error k a)
    (hZero : ∀ k < distance, ∀ a, a.selected = ∅ → error k a ≤ 0)
    (hGeneral : ∀ k < distance, ∀ a, a.BlackStar (checkerboardSevenBlack hEven phase) →
      error k a ≤ (generalStopPrice a (checkerboardSevenBlack hEven phase) : ℝ))
    (hStarPrice : ∀ k < distance, ∀ a (z : TorusVertex L L) (shape around : Fin 4),
      a.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart z around) →
      error k a ≤ (starPrice (!(checkerboardSevenBlack hEven phase z)) shape : ℝ))
    (hStep : ∀ (k : ℕ) (a : Cut (torusGraph L L)) (y : TorusVertex L L) (kind : PlanarDeletionKind),
      let d := a.trimForStar
      y ∈ a.selected.image Prod.fst →
      (match kind with
       | .detached => d.freshNeighbors y = ∅
       | .signed => (d.freshNeighbors y).Nonempty ∧ spectators d y = ∅
       | .mixed => (d.freshNeighbors y).Nonempty) →
      error (k + 1) a ≤ discountedDeletionCharge d (checkerboardSevenBlack hEven phase) y kind
        (fun K ↦ error k (starTorusWitnessChild d y K true))
        (fun K ↦ error k (starTorusWitnessChild d y K false)))
    (hWitness : ∀ shape turns,
      c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart root turns) →
      ∃ witness : IsolatedStarWitness (checkerboardSevenBlack hEven phase root) shape,
        witness.node.header.depth ≤ distance) :
    ∃ shape turns : Fin 4,
      c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart root turns) ∧
      c.selected.card = starArity shape ∧
      (∀ e ∈ c.selected, checkerboardSevenBlack hEven phase e.1 = !(checkerboardSevenBlack hEven phase root)) ∧
      error distance c < (starPrice (!(checkerboardSevenBlack hEven phase root)) shape : ℝ) := by
  obtain ⟨shape, turns, hRemoved, hSelected, hArity, hReceivers⟩ :=
    starTorus_cut_colored_classify (by omega) hEven phase c root hCenter hNonempty hCard
  obtain ⟨witness, hDistance⟩ := hWitness shape turns hSelected
  have hRemoved' : c.removed = ({0} : Finset StarPoint).image (starTorusChart root turns) := by
    rw [Finset.image_singleton, ← hRemoved]
  have hR : ∀ p ∈ ({0} : Finset StarPoint), inOffsetBox 1 p := by
    simp [inOffsetBox]
  have hE : ∀ e ∈ starRepresentativeEdges shape, inOffsetBox 1 e.1 ∧ inOffsetBox 1 e.2 := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨starSpoke_inOffsetBox i, by simp [inOffsetBox]⟩
  have hStar : c.BlackStar (checkerboardSevenBlack hEven phase) := by
    have hSubset : c.blackSelected (checkerboardSevenBlack hEven phase) ⊆ c.selected :=
      Finset.filter_subset _ _
    refine ⟨(Finset.card_le_card hSubset).trans hCard, ?_⟩
    intro e he f hf
    have hParent (g : TorusVertex L L × TorusVertex L L) (hg : g ∈ c.selected) : g.2 = root :=
      Finset.mem_singleton.mp (hCenter ▸ (c.valid g hg).2.2)
    exact (hParent e (Cut.mem_blackSelected.mp he).1).trans (hParent f (Cut.mem_blackSelected.mp hf).1).symm
  have hFrame : witness.node.header.cut.map witness.frame =
      (PlanarCutSummary.ofEdges {0} (starRepresentativeEdges shape)).trim :=
    witness.canonicalCut.trans (canonicalStar_trim shape).symm
  have hHorizon := witness.horizon
  have hValue := starTorus_checkedWitness_bound (r := 1) hEven phase root turns witness.table
    witness.blocksChecked error distance hNonneg hZero hGeneral hStarPrice hStep
    witness.node witness.nodeAtIndex hDistance le_rfl (by omega) c {0} (starRepresentativeEdges shape)
    hRemoved' hSelected hR hE hStar witness.frame witness.preservesColor hFrame
  exact ⟨shape, turns, hSelected, hArity, hReceivers, hValue.trans_lt
    (realGrid_lt_of_lt_roundDown _ (starPrice_nonneg _ shape) witness.strictPrice)⟩

end PEPSProofs.ReadoutBorn.CheckerboardStar
