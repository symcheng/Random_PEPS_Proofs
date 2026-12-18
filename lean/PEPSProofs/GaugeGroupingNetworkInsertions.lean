import TNLean.PEPS.GraphInsertedBondState
import PEPSProofs.GaugeGroupingInsertion

/-! Coherent summation of record labels in TNLean's native graph contraction. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {V X : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The native graph contraction is multilinear in independent insertions on its virtual bonds. -/
theorem graphInsertedBondNetwork_sum_labels {P : V → Type*}
    {J : Edge Γ → Type*} [∀ e, Fintype (J e)]
    (K : (e : Edge Γ) → J e → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (σ : (v : V) → P v) :
    (∑ j : (e : Edge Γ) → J e, graphInsertedBondNetwork (fun e ↦ K e (j e)) A σ) =
      graphInsertedBondNetwork (fun e ↦ ∑ u : J e, K e u) A σ := by
  classical
  unfold graphInsertedBondNetwork
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [Matrix.sum_apply]
  exact (Fintype.prod_sum (fun e u ↦ K e u (ζ e).1 (ζ e).2)).symm

/-- Resolving every native bond into the gauge projectors and summing all its labels
restores exactly the original state coefficient. -/
theorem graphGaugeRecords_sum {P : V → Type*}
    (G : Edge Γ → (Matrix X X ℂ)ˣ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (σ : (v : V) → P v) :
    (∑ j : Edge Γ → X, graphInsertedBondNetwork
      (fun e ↦ gaugeCoordinateProjection (G e) (j e)) A σ) = graphBondNetwork A σ := by
  rw [graphInsertedBondNetwork_sum_labels]
  simp only [sum_gaugeCoordinateProjection, graphInsertedBondNetwork_one]

/-- Each coherently summed edge has a free gauge label. The other edges have one dummy choice. -/
def freeGaugeLabel (free : Edge Γ → Bool) (e : Edge Γ) (X : Type*) :=
  if free e then X else PUnit

instance (free : Edge Γ → Bool) (e : Edge Γ) :
    Fintype (freeGaugeLabel free e X) := by
  unfold freeGaugeLabel
  split <;> infer_instance

private def gaugeResolutionChoices (free : Edge Γ → Bool)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (K : Edge Γ → Matrix X X ℂ)
    (e : Edge Γ) (j : freeGaugeLabel free e X) : Matrix X X ℂ :=
  if h : free e then
    gaugeCoordinateProjection (G e) (cast (ite_eq_left h) j)
  else K e

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem sum_gaugeResolutionChoices (free : Edge Γ → Bool)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (K : Edge Γ → Matrix X X ℂ) (e : Edge Γ) :
    (∑ j : freeGaugeLabel free e X, gaugeResolutionChoices free G K e j) =
      if free e then 1 else K e := by
  classical
  by_cases h : free e
  · let e' : freeGaugeLabel free e X ≃ X := Equiv.cast (ite_eq_left h)
    have heq (j : X) : cast (ite_eq_left h) (e'.symm j) = j := e'.apply_symm_apply j
    rw [← e'.symm.sum_comp, ite_eq_left h]
    simp only [gaugeResolutionChoices, dite_eq_left h, heq, sum_gaugeCoordinateProjection]
  · let e' : freeGaugeLabel free e X ≃ PUnit := Equiv.cast (ite_eq_right h)
    rw [← e'.symm.sum_comp]
    simp [gaugeResolutionChoices, h]

/-- Coherently summing any chosen subset of labels restores identity on exactly those edges.
The insertions on the retained edges may be arbitrary matrices. -/
theorem graphGaugeRecords_sum_free {P : V → Type*} (free : Edge Γ → Bool)
    (G : Edge Γ → (Matrix X X ℂ)ˣ) (K : Edge Γ → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (σ : (v : V) → P v) :
    (∑ j : (e : Edge Γ) → freeGaugeLabel free e X,
      graphInsertedBondNetwork (fun e ↦ gaugeResolutionChoices free G K e (j e)) A σ) =
      graphInsertedBondNetwork (fun e ↦ if free e then 1 else K e) A σ := by
  rw [graphInsertedBondNetwork_sum_labels]
  simp only [sum_gaugeResolutionChoices]

end PEPSProofs.GaugeGrouping
