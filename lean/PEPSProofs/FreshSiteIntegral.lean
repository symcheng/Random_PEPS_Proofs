module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Product-law conditioning used for the independent fresh tensor in `thm:A`
and the single-hole readout in `fd:thm:fivefull`. -/

@[expose] public section

namespace PEPSProofs

open MeasureTheory

/-- A nonnegative readout error with an integrable bound on its conditional mean
is jointly integrable. Its mean is bounded by the mean of the conditional bound. -/
theorem integral_fresh_site_bound {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]
    (μ : Measure R) [SFinite μ] (ν : Measure X) [SFinite ν]
    {error : R × X → ℝ} {bound : R → ℝ}
    (hemeas : AEStronglyMeasurable error (μ.prod ν)) (hnonneg : ∀ z, 0 ≤ error z)
    (hbound : Integrable bound μ)
    (hconditional : ∀ᵐ r ∂μ, Integrable (fun x ↦ error (r, x)) ν ∧
      (∫ x, error (r, x) ∂ν) ≤ bound r) :
    Integrable error (μ.prod ν) ∧ (∫ z, error z ∂μ.prod ν) ≤ ∫ r, bound r ∂μ := by
  have hmean_nonneg (r : R) : 0 ≤ ∫ x, error (r, x) ∂ν :=
    integral_nonneg (fun x ↦ hnonneg (r, x))
  have hmean_int : Integrable (fun r ↦ ∫ x, error (r, x) ∂ν) μ := by
    refine hbound.mono' hemeas.integral_prod_right' ?_
    filter_upwards [hconditional] with r hr
    simpa only [Real.norm_of_nonneg (hmean_nonneg r)] using hr.2
  have hjoint : Integrable error (μ.prod ν) := by
    refine (integrable_prod_iff hemeas).mpr ⟨?_, ?_⟩
    · exact hconditional.mono (fun _ h ↦ h.1)
    · simp_rw [fun z ↦ Real.norm_of_nonneg (hnonneg z)]
      exact hmean_int
  refine ⟨hjoint, ?_⟩
  rw [integral_prod error hjoint]
  exact integral_mono_ae hmean_int hbound (hconditional.mono (fun _ h ↦ h.2))

section IndependentSites

variable {n : ℕ} {A : Fin (n + 1) → Type*} [∀ j, MeasurableSpace (A j)]

/-- Separate site `i` from all other sites, in the order (rest, fresh). -/
def splitFreshSite (i : Fin (n + 1)) :
    (∀ j, A j) ≃ᵐ (∀ j : Fin n, A (i.succAbove j)) × A i :=
  (MeasurableEquiv.piFinSuccAbove A i).trans MeasurableEquiv.prodComm

theorem splitFreshSite_measurePreserving (μ : ∀ j, Measure (A j)) [∀ j, SigmaFinite (μ j)]
    (i : Fin (n + 1)) :
    MeasurePreserving (splitFreshSite i) (Measure.pi μ)
      ((Measure.pi fun j : Fin n ↦ μ (i.succAbove j)).prod (μ i)) :=
  Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ i)

/-- Lift an estimate conditional on the other sites to the original independent
product law. The estimator error may depend on every site. -/
theorem integral_product_fresh_site_bound (μ : ∀ j, Measure (A j)) [∀ j, SigmaFinite (μ j)]
    (i : Fin (n + 1)) (error : (∀ j, A j) → ℝ)
    (bound : (∀ j : Fin n, A (i.succAbove j)) → ℝ)
    (hemeas : AEStronglyMeasurable error (Measure.pi μ)) (hnonneg : ∀ z, 0 ≤ error z)
    (hbound : Integrable bound (Measure.pi fun j : Fin n ↦ μ (i.succAbove j)))
    (hconditional : ∀ᵐ r ∂(Measure.pi fun j : Fin n ↦ μ (i.succAbove j)),
      Integrable (fun x ↦ error ((splitFreshSite i).symm (r, x))) (μ i) ∧
      (∫ x, error ((splitFreshSite i).symm (r, x)) ∂μ i) ≤ bound r) :
    Integrable error (Measure.pi μ) ∧
      (∫ z, error z ∂Measure.pi μ) ≤ ∫ r, bound r ∂(Measure.pi fun j : Fin n ↦ μ (i.succAbove j)) := by
  let e := splitFreshSite (A := A) i
  have he := (splitFreshSite_measurePreserving μ i).symm e
  have result := integral_fresh_site_bound _ (μ i)
    (hemeas.comp_quasiMeasurePreserving he.quasiMeasurePreserving)
    (fun z ↦ hnonneg (e.symm z)) hbound hconditional
  exact ⟨(he.integrable_comp_emb e.symm.measurableEmbedding).mp result.1,
    (he.integral_comp' error ▸ result.2)⟩

end IndependentSites

section GraphSites

variable {V : Type*} [DecidableEq V] {A : V → Type*} [∀ v, MeasurableSpace (A v)]

@[instance_reducible] def freshVertexSingleton (v : V) : Unique {w : V // w = v} where
  default := ⟨v, rfl⟩
  uniq w := Subtype.ext w.2

/-- Isolate one designated vertex without changing the graph's native index type. -/
def splitFreshVertex (v : V) :
    (∀ w, A w) ≃ᵐ ((w : {u // u ≠ v}) → A w) × A v :=
  letI := freshVertexSingleton v
  (MeasurableEquiv.piEquivPiSubtypeProd A (fun w ↦ w = v)).trans
    ((MeasurableEquiv.prodCongr
      (MeasurableEquiv.piUnique (fun w : {w // w = v} ↦ A w))
      (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodComm)

theorem splitFreshVertex_measurePreserving [Fintype V] (μ : ∀ v, Measure (A v))
    [∀ v, SigmaFinite (μ v)] (v : V) :
    MeasurePreserving (splitFreshVertex v) (Measure.pi μ)
      ((Measure.pi fun w : {u // u ≠ v} ↦ μ w).prod (μ v)) := by
  let _ := freshVertexSingleton v
  let _ : Fintype {w : V // w = v} := Subtype.fintype (fun w ↦ w = v)
  have hrest := measurePreserving_piEquivPiSubtypeProd μ (fun w ↦ w = v)
  have hfresh := measurePreserving_piUnique (fun w : {w // w = v} ↦ μ w)
  exact Measure.measurePreserving_swap.comp ((hfresh.prod (MeasurePreserving.id _)).comp hrest)

theorem splitFreshVertex_apply (v : V) (x : ∀ w, A w) :
    splitFreshVertex v x = (fun w : {u : V // u ≠ v} ↦ x w, x v) := rfl

theorem splitFreshVertex_symm_root (v : V) (x : ((w : {u // u ≠ v}) → A w) × A v) :
    (splitFreshVertex v).symm x v = x.2 := by
  have h := congrArg Prod.snd ((splitFreshVertex v).apply_symm_apply x)
  simpa only [splitFreshVertex_apply] using h

theorem splitFreshVertex_symm_off_root (v : V) (x : ((w : {u // u ≠ v}) → A w) × A v)
    (w : {u // u ≠ v}) : (splitFreshVertex v).symm x w = x.1 w := by
  have h := congrArg (fun y : ((w : {u // u ≠ v}) → A w) × A v ↦ y.1 w)
    ((splitFreshVertex v).apply_symm_apply x)
  simpa only [splitFreshVertex_apply] using h

end GraphSites

end PEPSProofs
