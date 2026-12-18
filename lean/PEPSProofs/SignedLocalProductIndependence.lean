import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Independence of candidate events on disjoint blocks of sites.
An event may use arbitrary measurable tests on all sites of its block. -/

namespace PEPSProofs.SignedLocalProduct

open MeasureTheory ProbabilityTheory

variable {V X : Type*} [MeasurableSpace X] [Zero X]

/-- Only the coordinates in S enter the test. -/
def ReadsBlock (S : Finset V) (A : Set (V → X)) : Prop :=
  ∀ ω ω', (∀ v ∈ S, ω v = ω' v) → (ω ∈ A ↔ ω' ∈ A)

private theorem ReadsBlock.measurable_comap {S : Finset V} {A : Set (V → X)}
    (h : ReadsBlock S A) (hm : MeasurableSet A) :
    MeasurableSet[MeasurableSpace.comap (fun ω : V → X ↦ fun i : S ↦ ω i) inferInstance] A := by
  classical
  refine ⟨Function.updateFinset (0 : V → X) S ⁻¹' A, measurable_updateFinset hm, ?_⟩
  ext ω
  refine h _ ω (fun v hv ↦ ?_)
  simp only [Function.updateFinset, dite_eq_left hv]

/-- Independence follows from locality and the product law alone. -/
theorem independent_blocks [Fintype V] (μ : V → Measure X) [∀ v, IsProbabilityMeasure (μ v)]
    {S T : Finset V} (hd : Disjoint S T) {A B : Set (V → X)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hA : ReadsBlock S A) (hB : ReadsBlock T B) :
    IndepSet A B (Measure.pi μ) := by
  have hi : iIndepFun (fun v (ω : V → X) ↦ ω v) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h := hi.indepFun_finset S T hd (fun v ↦ measurable_pi_apply v)
  exact Indep.indepSet_of_measurableSet h (hA.measurable_comap ha) (hB.measurable_comap hb)

end PEPSProofs.SignedLocalProduct
