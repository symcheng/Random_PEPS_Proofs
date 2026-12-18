import PEPSProofs.CheckerboardStarTorusWitnessActualEntry

/-! Start the isolated witness on a star whose actual cut can also
contain old deletions outside the witness chart. -/

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If all selected edges use the same deleted parent, keeping only
that parent is a relaxation with exactly the same oriented edges. -/
theorem relaxation_isolatedStar_of_parent (c : Cut G) (root : V)
    (hParent : ∀ e ∈ c.selected, e.2 = root) (hNonempty : c.selected.Nonempty) :
    ∃ hNeighbors : c.selected.image Prod.fst ⊆ G.neighborFinset root,
      c.Relaxation (isolatedStar root (c.selected.image Prod.fst) hNeighbors) := by
  let J := c.selected.image Prod.fst
  have hJ : J ⊆ G.neighborFinset root := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr ((hParent e he) ▸ (c.valid e he).1.symm)
  obtain ⟨e, he⟩ := hNonempty
  have hCenter : root ∈ c.removed := hParent e he ▸ (c.valid e he).2.2
  refine ⟨hJ, Finset.singleton_subset_iff.mpr hCenter, ?_⟩
  change J.image (fun v ↦ (v, root)) = c.selected
  ext f
  constructor
  · intro hf
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hv
    have hEdge : g = (v, root) := Prod.ext heq (hParent g hg)
    exact hEdge ▸ hg
  · intro hf
    exact Finset.mem_image.mpr
      ⟨f.1, Finset.mem_image_of_mem _ hf, Prod.ext rfl (hParent f hf).symm⟩

end PEPSProofs.FrontierFive.Cut

namespace PEPSProofs.ReadoutBorn.CheckerboardStar

open TNLean.PEPS (TorusVertex torusGraph)
open PEPSProofs.FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [DecidableRel (torusGraph L L).Adj]
variable [LinearOrder (TorusVertex L L)]

/-- Apply a witness for the specified shape and rotation to a cut with
arbitrary previous deletions. This keeps opposite and adjacent pairs
distinct in the induction hypothesis at the next distance. -/
theorem starTorus_checkedShapeWithHistory_actual_bound
    (hSize : 25 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (root : TorusVertex L L) (c : Cut (torusGraph L L))
    (shape turns : Fin 4)
    (hActualSelected : c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart root turns))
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
    (witness : IsolatedStarWitness (checkerboardSevenBlack hEven phase root) shape)
    (hDistance : witness.node.header.depth ≤ distance) :
    error distance c < (starPrice (!(checkerboardSevenBlack hEven phase root)) shape : ℝ) := by
  have hParent : ∀ e ∈ c.selected, e.2 = root := by
    intro e he
    rw [hActualSelected] at he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact starTorusChart_zero root turns
  have hArity : ∀ s : Fin 4, 0 < starArity s ∧ starArity s ≤ 3 := by decide +kernel
  have hNonempty : c.selected.Nonempty := by
    rw [hActualSelected]
    apply Finset.Nonempty.image
    exact Finset.card_pos.mp ((starRepresentativeEdges_card shape).symm ▸ (hArity shape).1)
  have hCard : c.selected.card ≤ 3 := by
    rw [hActualSelected]
    exact Finset.card_image_le.trans ((starRepresentativeEdges_card shape).trans_le (hArity shape).2)
  let J := c.selected.image Prod.fst
  obtain ⟨hNeighbors, hRelax⟩ := c.relaxation_isolatedStar_of_parent root hParent hNonempty
  let isolated := Cut.isolatedStar root J hNeighbors
  have hSelectedIso : isolated.selected = c.selected := hRelax.selected_eq
  have hSelected := hSelectedIso.trans hActualSelected
  have hRemoved' : isolated.removed = ({0} : Finset StarPoint).image (starTorusChart root turns) := by
    rw [Finset.image_singleton, starTorusChart_zero]
    rfl
  have hR : ∀ p ∈ ({0} : Finset StarPoint), inOffsetBox 1 p := by simp [inOffsetBox]
  have hE : ∀ e ∈ starRepresentativeEdges shape, inOffsetBox 1 e.1 ∧ inOffsetBox 1 e.2 := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨starSpoke_inOffsetBox i, by simp [inOffsetBox]⟩
  have hJCard : J.card ≤ 3 := Finset.card_image_le.trans hCard
  have hStar : isolated.BlackStar (checkerboardSevenBlack hEven phase) :=
    Cut.isolatedStar_blackStar _ _ _ hNeighbors hJCard
  have hTrim (s : Fin 4) : (PlanarCutSummary.ofEdges {0} (starRepresentativeEdges s)).trim =
      PlanarCutSummary.ofEdges {0} (starRepresentativeEdges s) := by
    fin_cases s <;> decide +kernel
  have hFrame : witness.node.header.cut.map witness.frame =
      (PlanarCutSummary.ofEdges {0} (starRepresentativeEdges shape)).trim :=
    witness.canonicalCut.trans (hTrim shape).symm
  have hHorizon := witness.horizon
  have hValue := starTorus_checkedWitness_bound_of_relaxation (r := 1) hEven phase root turns witness.table
    witness.blocksChecked error distance hNonneg hZero hGeneral hStarPrice hStep
    witness.node witness.nodeAtIndex hDistance le_rfl (by omega) c isolated hRelax
    {0} (starRepresentativeEdges shape) hRemoved' hSelected hR hE hStar witness.frame witness.preservesColor hFrame
  have hPrice (b : Bool) (s : Fin 4) : 0 ≤ starPrice b s := by
    cases b <;> fin_cases s <;> decide +kernel
  exact hValue.trans_lt (realGrid_lt_of_lt_roundDown _ (hPrice _ shape) witness.strictPrice)

/-- A checked isolated-star witness bounds the actual error of a star
with any earlier deletion history. The canonical chart contains only
the retained center at entry. Every actual child in the analytic
one-site estimate keeps its original history. -/
theorem starTorus_checkedStarWithHistory_actual_bound
    (hSize : 25 ≤ L) (hEven : 2 ∣ L) (phase : ZMod 2)
    (root : TorusVertex L L) (c : Cut (torusGraph L L))
    (hParent : ∀ e ∈ c.selected, e.2 = root)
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
  let J := c.selected.image Prod.fst
  obtain ⟨hNeighbors, hRelax⟩ := c.relaxation_isolatedStar_of_parent root hParent hNonempty
  let isolated := Cut.isolatedStar root J hNeighbors
  have hSelectedIso : isolated.selected = c.selected := hRelax.selected_eq
  have hIsoNonempty : isolated.selected.Nonempty := hSelectedIso ▸ hNonempty
  have hIsoCard : isolated.selected.card ≤ 3 := hSelectedIso ▸ hCard
  obtain ⟨shape, turns, hRemoved, hSelected, hArity, hColor⟩ :=
    starTorus_cut_colored_classify (by omega) hEven phase isolated root rfl hIsoNonempty hIsoCard
  have hActualSelected : c.selected = (starRepresentativeEdges shape).image (starTorusEdgeChart root turns) :=
    hSelectedIso.symm.trans hSelected
  obtain ⟨witness, hDistance⟩ := hWitness shape turns hActualSelected
  exact ⟨shape, turns, hActualSelected, hSelectedIso ▸ hArity, hSelectedIso ▸ hColor,
    starTorus_checkedShapeWithHistory_actual_bound hSize hEven phase root c shape turns hActualSelected
      error distance hNonneg hZero hGeneral hStarPrice hStep witness hDistance⟩

end PEPSProofs.ReadoutBorn.CheckerboardStar
