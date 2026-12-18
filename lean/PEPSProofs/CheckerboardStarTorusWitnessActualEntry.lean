import PEPSProofs.CheckerboardStarTorusWitnessEntry
import PEPSProofs.CheckerboardStarTorusWitnessRelaxed

/-! The isolated-star input to the paired induction. The witness can
trim its chart history without changing the actual error arguments. -/

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

/-- A checked certificate for the matching isolated-star shape proves a
strict actual error bound at the receiver tariff. The local estimate
applies to genuine torus cuts and their actual child cuts. -/
theorem starTorus_checkedIsolatedStar_actual_bound (hSize : 25 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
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
      y ∈ a.selected.image Prod.fst →
      (match kind with
       | .detached => a.freshNeighbors y = ∅
       | .signed => (a.freshNeighbors y).Nonempty ∧ spectators a y = ∅
       | .mixed => (a.freshNeighbors y).Nonempty) →
      error (k + 1) a ≤ discountedDeletionCharge a (checkerboardSevenBlack hEven phase) y kind
        (fun K ↦ error k (starTorusWitnessChild a y K true))
        (fun K ↦ error k (starTorusWitnessChild a y K false)))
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
  have hR : ∀ p ∈ ({0} : Finset StarPoint), inOffsetBox 1 p := by simp [inOffsetBox]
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
  have hTrim (s : Fin 4) : (PlanarCutSummary.ofEdges {0} (starRepresentativeEdges s)).trim =
      PlanarCutSummary.ofEdges {0} (starRepresentativeEdges s) := by
    fin_cases s <;> decide +kernel
  have hFrame : witness.node.header.cut.map witness.frame =
      (PlanarCutSummary.ofEdges {0} (starRepresentativeEdges shape)).trim :=
    witness.canonicalCut.trans (hTrim shape).symm
  have hHorizon := witness.horizon
  have hValue := starTorus_checkedWitness_bound_of_relaxation (r := 1) hEven phase root turns witness.table
    witness.blocksChecked error distance hNonneg hZero hGeneral hStarPrice hStep
    witness.node witness.nodeAtIndex hDistance le_rfl (by omega) c c ⟨Finset.Subset.refl _, rfl⟩
    {0} (starRepresentativeEdges shape) hRemoved' hSelected hR hE hStar witness.frame witness.preservesColor hFrame
  have hPrice (b : Bool) (s : Fin 4) : 0 ≤ starPrice b s := by
    cases b <;> fin_cases s <;> decide +kernel
  exact ⟨shape, turns, hSelected, hArity, hReceivers, hValue.trans_lt
    (realGrid_lt_of_lt_roundDown _ (hPrice _ shape) witness.strictPrice)⟩

end PEPSProofs.ReadoutBorn.CheckerboardStar
