import PEPSProofs.AmplitudeFinitePowersSwitch
import PEPSProofs.FrontierGraphDeletion

/-! Transport the selected boundary through deletion of a separated inactive site. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open FrontierFive
open FrontierFive.Cut (AtVertex)
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {c d : Cut G} {w : V}

structure InactiveHole (c d : Cut G) (w : V) : Prop where
  fresh : w ∉ c.removed
  removed : d.removed = insert w c.removed
  separate : ∀ e : c.BoundaryEdge, ¬ AtVertex w e.val
  keep : ∀ e : d.BoundaryEdge, d.IsSelected e ↔ ¬ AtVertex w e.val

variable (H : InactiveHole c d w)

include H
omit [Fintype V] [DecidableRel G.Adj] in
theorem InactiveHole.old (e : d.SelectedEdge) : c.IsBoundary e.val.val := by
  have he := (H.keep e.val).mp e.property
  exact ((c.boundary_after_insert d w H.fresh H.removed e.val.val).mp
    e.val.property).resolve_right (fun h ↦ he h.2) |>.1

def InactiveHole.survivingEdge : d.SelectedEdge ≃ c.BoundaryEdge where
  toFun e := ⟨e.val.val, H.old e⟩
  invFun e := ⟨⟨e.val, (c.boundary_after_insert d w H.fresh H.removed _).mpr
    (Or.inl ⟨e.property, H.separate e⟩)⟩, (H.keep _).mpr (H.separate e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem InactiveHole.atRoot (e : d.TracedEdge) : AtVertex w e.val.val := by
  exact of_not_not (fun he ↦ e.property ((H.keep e.val).mpr he))

def InactiveHole.tracedEdge : d.TracedEdge ≃ c.FreshEdge w where
  toFun e := ⟨⟨e.val.val, ((c.boundary_after_insert d w H.fresh H.removed _).mp
    e.val.property).resolve_left (fun h ↦ h.2 (H.atRoot e)) |>.1⟩, H.atRoot e⟩
  invFun e := ⟨⟨e.val.val, (c.boundary_after_insert d w H.fresh H.removed _).mpr
    (Or.inr ⟨e.val.property, e.property⟩)⟩, fun h ↦ (H.keep _).mp h e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def InactiveHole.kept : (c.BoundaryEdge → Fin D) ≃ (d.SelectedEdge → Fin D) :=
  Equiv.arrowCongr H.survivingEdge.symm (Equiv.refl _)

def InactiveHole.traced : (c.FreshEdge w → Fin D) ≃ (d.TracedEdge → Fin D) :=
  Equiv.arrowCongr H.tracedEdge.symm (Equiv.refl _)

omit [Fintype V] [DecidableRel G.Adj] in
theorem InactiveHole.split (b : c.BoundaryEdge → Fin D) (f : c.FreshEdge w → Fin D) :
    c.childBoundary d w H.fresh H.removed b f = d.splitBoundary.symm (H.kept b, H.traced f) := by
  apply d.splitBoundary.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext e
    change c.childBoundary d w H.fresh H.removed b f e.val = _
    rw [Cut.childBoundary, dite_eq_right ((H.keep _).mp e.property)]
    rfl
  · funext e
    change c.childBoundary d w H.fresh H.removed b f e.val = _
    rw [Cut.childBoundary, dite_eq_left (H.atRoot e)]
    rfl

omit [Fintype V] in
theorem InactiveHole.root_eq (a b : c.BoundaryEdge → Fin D) (f g : c.FreshEdge w → Fin D) :
    c.rootLabels w H.fresh a f = c.rootLabels w H.fresh b g ↔ f = g := by
  constructor
  · intro h
    funext e
    have he := congrFun h (⟨e.val.val, e.property⟩ : TNLean.PEPS.IncidentEdge G w)
    simp only [Cut.rootLabels, dite_eq_left e.val.property] at he
    exact he
  · rintro rfl
    funext e
    have hi : c.IsInternal e.val := by
      by_contra hn
      exact H.separate ⟨e.val, c.boundary_of_not_internal ⟨w, H.fresh⟩ e hn⟩ e.property
    simp only [Cut.rootLabels, dite_eq_left hi]

theorem InactiveHole.glue (T : SiteRows G D 1) (U : Finset V) (hw : w ∉ U) :
    c.glueKernel d w H.fresh H.removed (activityOperators T U w) (d.cutState T U) =
      (d.selectedState T U).submatrix H.kept H.kept := by
  ext a b
  rw [Cut.glueKernel, Matrix.of_apply, activityOperators, ite_eq_right hw]
  simp only [Matrix.one_apply, H.root_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Matrix.submatrix_apply, Cut.selectedState]
  unfold Matrix.partialTraceRight
  refine Fintype.sum_equiv H.traced _ _ fun f ↦ ?_
  rw [H.split, H.split]
  rfl

theorem InactiveHole.purity_eq (T : SiteRows G D 1) (U : Finset V) (hw : w ∉ U)
    (htr : (d.cutGram T U).trace ≠ 0) :
    purity (c.cutState T U) = purity (d.selectedState T U) := by
  have he := c.cutState_glue d w H.fresh H.removed T U htr
  dsimp only at he
  rw [H.glue T U hw, Matrix.trace_submatrix_equiv, d.selectedState_trace T U htr,
    inv_one, one_smul] at he
  rw [he, purity, purity, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]

omit H in
theorem pair_separated {v w : V} (hne : v ≠ w) (hsep : ¬ G.Adj v w) :
    InactiveHole (exteriorCut G {v}) (pairCut G v w) w := by
  have hd : (pairCut G v w).removed = insert w (exteriorCut G {v}).removed := by
    change ({v, w} : Finset V) = insert w {v}
    exact Finset.pair_comm v w
  have hw : w ∉ (exteriorCut G {v}).removed := by simpa [exteriorCut] using hne.symm
  refine ⟨hw, hd, ?_, ?_⟩
  · intro e he
    have ha := e.val.property.2
    have hb := e.property
    simp only [Cut.IsBoundary, exteriorCut, Finset.mem_singleton] at hb
    unfold AtVertex at he
    grind [SimpleGraph.adj_comm]
  · intro e
    have ha := e.val.property.2
    have hb := e.property
    change ((e.val.val.1 ∈ ({v, w} : Finset V) ∧ e.val.val.2 ∉ ({v, w} : Finset V)) ∨
      (e.val.val.1 ∉ ({v, w} : Finset V) ∧ e.val.val.2 ∈ ({v, w} : Finset V))) at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    simp only [Cut.IsSelected, pairCut_selected hsep, AtVertex]
    grind [SimpleGraph.adj_comm]

omit H in
theorem selected_eq_cavity [NeZero D] {v w : V} (hne : v ≠ w) (hsep : ¬ G.Adj v w)
    {U : Finset V} (hw : w ∉ U) :
    selectedPurity (pairCut G v w) U =ᵐ[gaussianGraphLaw G D 1] cavityP U v := by
  filter_upwards [gaussian_cut_nonzero (G := G) (NeZero.ne D)] with x hx
  have h := (pair_separated hne hsep).purity_eq (gaussianGraphRows x) U hw (hx _ _)
  rw [cavityP, cavity_numbering, purity, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]
  exact h.symm

end PEPSProofs.AmplitudeFinitePowers
