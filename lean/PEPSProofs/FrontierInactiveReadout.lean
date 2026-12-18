import PEPSProofs.FrontierActualReadout
import PEPSProofs.FrontierSelectedChannel
import PEPSProofs.FrontierGaussianReadout

/-! Inactive selected roots kill every selected coordinate. -/

open MeasureTheory
open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)
open scoped Matrix BigOperators Kronecker ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

open FrontierTracelessBasis

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

def liftRootSelection (c : Cut G) (v : V) (e : c.RootSelectedEdge v) : c.SelectedEdge :=
  ⟨e.val.val, e.property⟩

def liftOtherSelection (c : Cut G) (v : V) (e : c.OtherSelectedEdge v) : c.SelectedEdge :=
  ⟨e.val.val, e.property⟩

def splitSelectedDomain (c : Cut G) (v : V) :
    c.RootSelectedEdge v ⊕ c.OtherSelectedEdge v ≃ c.SelectedEdge :=
  let e₁ : c.RootSelectedEdge v ≃ {e : c.SelectedEdge // AtVertex v e.val.val} :=
    { toFun := fun e ↦ ⟨c.liftRootSelection v e, e.val.property⟩
      invFun := fun e ↦ ⟨⟨e.val.val, e.property⟩, e.val.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e₂ : c.OtherSelectedEdge v ≃ {e : c.SelectedEdge // ¬ AtVertex v e.val.val} :=
    { toFun := fun e ↦ ⟨c.liftOtherSelection v e, e.val.property⟩
      invFun := fun e ↦ ⟨⟨e.val.val, e.property⟩, e.val.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl fun e : c.SelectedEdge ↦ AtVertex v e.val.val)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitSelected_recombine_root (c : Cut G) (v : V)
    (a : c.RootSelectedEdge v → Fin D) (b : c.OtherSelectedEdge v → Fin D) (e : c.RootSelectedEdge v) :
    (c.splitSelectedFrontier v).symm (a, b) (c.liftRootSelection v e) = a e := by
  simp [splitSelectedFrontier, liftRootSelection, Equiv.piEquivPiSubtypeProd,
    e.val.property]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splitSelected_recombine_other (c : Cut G) (v : V)
    (a : c.RootSelectedEdge v → Fin D) (b : c.OtherSelectedEdge v → Fin D) (e : c.OtherSelectedEdge v) :
    (c.splitSelectedFrontier v).symm (a, b) (c.liftOtherSelection v e) = b e := by
  simp [splitSelectedFrontier, liftOtherSelection, Equiv.piEquivPiSubtypeProd,
    e.val.property]
  rfl

set_option maxHeartbeats 1800000 in
/-- Product observables factor over the selected root legs and the remaining selected legs. -/
theorem selectedProduct_at_root (c : Cut G) (v : V) (label : c.SelectedEdge → Direction D) :
    (c.selectedProduct label).submatrix (c.splitSelectedFrontier v).symm
      (c.splitSelectedFrontier v).symm =
      indexedObservable (label ∘ c.liftRootSelection v) ⊗ₖ
        indexedObservable (label ∘ c.liftOtherSelection v) := by
  let : Fintype (c.RootSelectedEdge v ⊕ c.OtherSelectedEdge v) := instFintypeSum _ _
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [Matrix.submatrix_apply, selectedProduct, indexedObservable, Matrix.kronecker_apply]
  rw [← (c.splitSelectedDomain v).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    change observable (label (c.liftRootSelection v e))
      ((c.splitSelectedFrontier v).symm (a, a') (c.liftRootSelection v e))
      ((c.splitSelectedFrontier v).symm (b, b') (c.liftRootSelection v e)) =
        observable (label (c.liftRootSelection v e)) (a e) (b e)
    rw [c.splitSelected_recombine_root, c.splitSelected_recombine_root]
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    change observable (label (c.liftOtherSelection v e))
      ((c.splitSelectedFrontier v).symm (a, a') (c.liftOtherSelection v e))
      ((c.splitSelectedFrontier v).symm (b, b') (c.liftOtherSelection v e)) =
        observable (label (c.liftOtherSelection v e)) (a' e) (b' e)
    rw [c.splitSelected_recombine_other, c.splitSelected_recombine_other]

private theorem indexedObservable_trace_zero {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (j : E → Direction D) : (indexedObservable j).trace = 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, indexedObservable]
  calc
    _ = ∏ e : E, (observable (j e)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by simp [observable_trace]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem rootSelected_nonempty (c : Cut G) (v : V) (hv : ∃ w, (v, w) ∈ c.selected) :
    Nonempty (c.RootSelectedEdge v) := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨ha, hv', hw'⟩ := c.valid (v, w) hw
  let e := Edge.ofAdj ha
  rcases Edge.ofAdj_endpoints ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hB : c.IsBoundary e := Or.inr ⟨h₁.symm ▸ hv', h₂.symm ▸ hw'⟩
    have hS : c.IsSelected (⟨e, hB⟩ : c.BoundaryEdge) := Or.inl (by
      change (e.val.1, e.val.2) ∈ c.selected
      rw [show e.val.1 = v from h₁, show e.val.2 = w from h₂]
      exact hw)
    exact ⟨⟨⟨⟨e, hB⟩, Or.inl h₁⟩, hS⟩⟩
  · have hB : c.IsBoundary e := Or.inl ⟨h₁.symm ▸ hw', h₂.symm ▸ hv'⟩
    have hS : c.IsSelected (⟨e, hB⟩ : c.BoundaryEdge) := Or.inr (by
      change (e.val.2, e.val.1) ∈ c.selected
      rw [show e.val.2 = v from h₂, show e.val.1 = w from h₁]
      exact hw)
    exact ⟨⟨⟨⟨e, hB⟩, Or.inr h₂⟩, hS⟩⟩

set_option maxHeartbeats 1800000 in
/-- Every selected coordinate vanishes in a profile with an inactive selected endpoint. -/
theorem selectedCoordinate_inactive_zero (c : Cut G) (A : SiteRows G D p) (U : Finset V)
    (v : V) (hv : ∃ w, (v, w) ∈ c.selected) (hvU : v ∉ U)
    (hchild : ((c.fullDeletion v).cutGram A U).trace ≠ 0) (j : c.SelectedEdge → Direction D) :
    (c.selectedState A U * c.selectedProduct j).trace = 0 := by
  classical
  let _ := c.rootSelected_nonempty v hv
  let e := (c.splitSelectedFrontier (D := D) v).symm
  have hT := Matrix.trace_submatrix_equiv e (c.selectedState A U * c.selectedProduct j)
  have hprod := c.selectedProduct_at_root v j
  have hz := c.selectedState_inactive_pairing_zero v
    (c.root_not_removed v (by obtain ⟨w, hw⟩ := hv; exact Finset.card_pos.mpr ⟨w, mem_selectedAt.mpr hw⟩)) A U hvU hchild
    (indexedObservable (j ∘ c.liftRootSelection v))
    (indexedObservable (j ∘ c.liftOtherSelection v))
    (indexedObservable_trace_zero _)
  rw [← Matrix.submatrix_mul_equiv (c.selectedState A U) (c.selectedProduct j) e e e] at hT
  rw [← hT]
  change ((c.selectedState A U).submatrix (c.splitSelectedFrontier v).symm
    (c.splitSelectedFrontier v).symm * (c.selectedProduct j).submatrix
    (c.splitSelectedFrontier v).symm (c.splitSelectedFrontier v).symm).trace = 0
  rw [hprod]
  exact hz

/-- A common inactive selected endpoint makes the mean frontier error zero. -/
theorem gaussianErrorMean_of_common_inactive [NeZero D] (hp : 1 < p) (c : Cut G) (v : V)
    (U U' : Finset V) (hSelected : 0 < (c.profile v).1) (hvU : v ∉ U) (hvU' : v ∉ U') :
    c.gaussianErrorMean (D := D) (p := p) U U' = 0 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (c.selectedAt v).card from hSelected)
  have hv : ∃ w, (v, w) ∈ c.selected := ⟨z, Cut.mem_selectedAt.mp hz⟩
  have hAE : ∀ᵐ x ∂gaussianGraphLaw G D p, c.observedErrorAt (gaussianGraphRows x) U U' = 0 := by
    filter_upwards [Cut.gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with x hx
    simp only [Cut.observedErrorAt, Matrix.sub_mul, Matrix.trace_sub,
      selectedCoordinate_inactive_zero c (gaussianGraphRows x) U v hv hvU (hx (c.fullDeletion v) U),
      selectedCoordinate_inactive_zero c (gaussianGraphRows x) U' v hv hvU' (hx (c.fullDeletion v) U'),
      sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  exact (integral_congr_ae hAE).trans (integral_zero _ _)

theorem observedErrorMean_of_common_inactive (hp : 1 < p) (c : Cut G) (v : V)
    (U U' : Finset V) (hSelected : 0 < (c.profile v).1) (hvU : v ∉ U) (hvU' : v ∉ U') :
    c.observedErrorMean (p := p) U U' = 0 :=
  c.gaussianErrorMean_of_common_inactive (D := 5) hp v U U' hSelected hvU hvU'

end

end PEPSProofs.FrontierFive.Cut
