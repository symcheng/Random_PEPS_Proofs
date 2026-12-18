import PEPSProofs.LowCornerGeometry
import PEPSProofs.FrontierContactMatrix
import PEPSProofs.FrontierInactiveReadout

/-! Deleting an inactive vertex with no selected leg leaves the observed
error unchanged. The parent and the empty-choice matrix child both give
the same partial trace of the fully selected child. -/

namespace PEPSProofs.LowCorner

open FrontierFive (Cut indexedObservable)
open FrontierFive.Cut (AtVertex)
open FrontierTracelessBasis (Direction)
open MeasureTheory
open scoped Matrix Kronecker


variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ} {c : Cut G} {x : V}

private theorem no_incident (hx : x ∉ c.removed) (hs : x ∉ sites c)
    (e : c.SelectedEdge) : ¬ AtVertex x e.val.val := by
  have ho (v u : V) (h : (v,u) ∈ c.selected) : v ≠ x ∧ u ≠ x := by
    constructor
    · rintro rfl
      exact hs (sites_iff.mpr ⟨u,h⟩)
    · rintro rfl
      exact hx (c.valid _ h).2.2
  rcases e.property with h | h
  · exact not_or.mpr (ho _ _ h)
  · exact not_or.mpr (ho _ _ h).symm

private noncomputable def parentEdge (hx : x ∉ c.removed) (hs : x ∉ sites c) :
    c.OtherSelectedEdge x ≃ c.SelectedEdge where
  toFun := c.liftOtherSelection x
  invFun e := ⟨⟨e.val, no_incident hx hs e⟩, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem empty_root (hx : x ∉ c.removed) (hs : x ∉ sites c) :
    IsEmpty (c.RootSelectedEdge x) := by
  exact ⟨fun e ↦ no_incident hx hs (c.liftRootSelection x e) e.val.property⟩

private theorem keep_iff (hx : x ∉ c.removed) (e : (c.fullDeletion x).SelectedEdge) :
    (c.child x ∅ true).IsSelected e.val ↔ ¬ AtVertex x e.val.val := by
  have ho (v u : V) (h : (v,u) ∈ (c.child x ∅ true).selected) : v ≠ x ∧ u ≠ x := by
    simp [Cut.child, Cut.eraseRoot] at h
    exact ⟨h.2, fun he ↦ hx (he ▸ (c.valid _ h.1).2.2)⟩
  have hk (v u : V) (h : (v,u) ∈ (c.fullDeletion x).selected) (hu : u ≠ x) :
      (v,u) ∈ (c.child x ∅ true).selected := by
    simp [Cut.fullDeletion, Cut.child, Cut.eraseRoot, Ne.symm hu] at h ⊢
    exact h
  constructor
  · rintro (h | h)
    · exact not_or.mpr (ho _ _ h)
    · exact not_or.mpr (ho _ _ h).symm
  · intro h
    rcases e.property with he | he
    · exact Or.inl (hk _ _ he (not_or.mp h).2)
    · exact Or.inr (hk _ _ he (not_or.mp h).1)

private noncomputable def childEdge (hx : x ∉ c.removed) :
    c.OtherSelectedEdge x ≃ (c.child x ∅ true).SelectedEdge where
  toFun e :=
    let d := (c.deletionSelectedOtherEquiv x hx).symm e
    ⟨d.val.val, (keep_iff hx d.val).mpr d.property⟩
  invFun e :=
    let d : (c.fullDeletion x).SelectedEdge :=
      ⟨e.val, e.property.imp (fun h ↦ c.child_selected_subset_fullDeletion x ∅ h)
        (fun h ↦ c.child_selected_subset_fullDeletion x ∅ h)⟩
    c.deletionSelectedOtherEquiv x hx ⟨d, (keep_iff hx d).mp e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def freshChildEdge (hx : x ∉ c.removed) :
    c.FreshEdge x ≃ (c.fullDeletion x).NewlyTraced (c.child x ∅ true).selected where
  toFun e :=
    let d := (c.deletionSelectedFreshEquiv x hx).symm e
    ⟨d.val, fun h ↦ (keep_iff hx d.val).mp h d.property⟩
  invFun e := c.deletionSelectedFreshEquiv x hx
    ⟨e.val, Classical.byContradiction fun h ↦ e.property ((keep_iff hx e.val).mpr h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem child_split (hx : x ∉ c.removed) (a : (c.fullDeletion x).SelectedEdge → Fin D) :
    (c.fullDeletion x).splitSelected (c.child x ∅ true).selected
      (c.child_selected_subset_fullDeletion x ∅) a =
      ((childEdge hx).arrowCongr (Equiv.refl _) ((c.splitDeletionSelected x hx a).2),
       (freshChildEdge hx).arrowCongr (Equiv.refl _) ((c.splitDeletionSelected x hx a).1)) := by
  rfl

private theorem child_split_symm (hx : x ∉ c.removed) (i : c.FreshEdge x → Fin D)
    (s : c.OtherSelectedEdge x → Fin D) :
    ((c.fullDeletion x).splitSelected (c.child x ∅ true).selected
      (c.child_selected_subset_fullDeletion x ∅)).symm
      ((childEdge hx).arrowCongr (Equiv.refl _) s,
       (freshChildEdge hx).arrowCongr (Equiv.refl _) i) =
      (c.splitDeletionSelected x hx).symm (i,s) := by
  apply ((c.fullDeletion x).splitSelected (D := D) (c.child x ∅ true).selected
    (c.child_selected_subset_fullDeletion x ∅)).injective
  rw [Equiv.apply_symm_apply, child_split hx, Equiv.apply_symm_apply]
  rfl

private theorem exchange_trace {I S P Q B : Type*} [Fintype I] [Fintype Q]
    (e : S ≃ P) (g : I ≃ Q) (f : P × Q ≃ B) (d : I × S ≃ B)
    (h : ∀ i s, f (e s, g i) = d (i, s)) (M : Matrix B B ℂ) :
    (Matrix.partialTraceRight (M.submatrix f f)).submatrix e e =
      Matrix.partialTraceLeft (M.submatrix d d) := by
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  rw [← g.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h, h]

private theorem child_marginal (hx : x ∉ c.removed) (A : SiteRows G D p) (U : Finset V) :
    let e := (childEdge hx).arrowCongr (Equiv.refl (Fin D))
    let d := (c.splitDeletionSelected (D := D) x hx).symm
    ((c.child x ∅ true).selectedState A U).submatrix e e =
      Matrix.partialTraceLeft (((c.fullDeletion x).selectedState A U).submatrix d d) := by
  intro e d
  rw [c.matrixChild_selectedState x ∅]
  exact exchange_trace e ((freshChildEdge hx).arrowCongr (Equiv.refl (Fin D)))
    ((c.fullDeletion x).splitSelected _ (c.child_selected_subset_fullDeletion x ∅)).symm
    d (child_split_symm hx) _

private theorem parent_split (hx : x ∉ c.removed) (hs : x ∉ sites c)
    (a : c.RootSelectedEdge x → Fin D) (s : c.OtherSelectedEdge x → Fin D) :
    (c.splitSelectedFrontier x).symm (a,s) =
      (parentEdge hx hs).arrowCongr (Equiv.refl (Fin D)) s := by
  have := empty_root hx hs
  apply (c.splitSelectedFrontier x).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (Subsingleton.elim _ _) rfl

set_option maxHeartbeats 1200000 in
private theorem parent_marginal [NeZero D] (hx : x ∉ c.removed) (hs : x ∉ sites c)
    (A : SiteRows G D p) (U : Finset V) (hu : x ∉ U)
    (ht : ((c.fullDeletion x).cutGram A U).trace ≠ 0) :
    let e := (parentEdge hx hs).arrowCongr (Equiv.refl (Fin D))
    let d := (c.splitDeletionSelected (D := D) x hx).symm
    (c.selectedState A U).submatrix e e =
      Matrix.partialTraceLeft (((c.fullDeletion x).selectedState A U).submatrix d d) := by
  classical
  intro e d
  have := empty_root hx hs
  let T := ((c.fullDeletion x).selectedState A U).submatrix d d
  let R := Matrix.tensorMapId (Cut.bathChannel (c.selectedRootRows x (c.rootChannelRows x hx A U))) T
  let coeff : ℂ := Fintype.card (c.RootTracedEdge x → Fin D)
  let I := (1 : Matrix (c.RootSelectedEdge x → Fin D) (c.RootSelectedEdge x → Fin D) ℂ)
  have hz : coeff ≠ 0 := by
    unfold coeff
    exact_mod_cast Fintype.card_ne_zero
  have ht' : T.trace = 1 := by
    unfold T
    rw [Matrix.trace_submatrix_equiv,
      (c.fullDeletion x).selectedState_trace A U ht]
  have hcore : R = coeff • (I ⊗ₖ Matrix.partialTraceLeft T) := by
    ext ⟨a, s⟩ ⟨b, t⟩
    change Matrix.tensorMapId _ T (a, s) (b, t) = _
    rw [Matrix.tensorMapId_apply, c.selectedRootBath_inactive x hx A U hu]
    have htr : (Matrix.bipartiteSlice T s t).trace = Matrix.partialTraceLeft T s t := rfl
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, htr]
    ring
  have hrt : R.trace = coeff := by
    rw [hcore, Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_one,
      Fintype.card_unique, Matrix.trace_partialTraceLeft, ht']
    simp
  have he := c.selectedState_eq_bathChannel x hx A U ht
  change _ = R.trace⁻¹ • R at he
  rw [hrt, hcore, inv_smul_smul₀ hz] at he
  let a : c.RootSelectedEdge x → Fin D := fun _ ↦ 0
  ext s t
  have he' := congrFun (congrFun he (a,s)) (a,t)
  rw [Matrix.submatrix_apply, parent_split hx hs, parent_split hx hs,
    Matrix.kronecker_apply, show I a a = 1 from Matrix.one_apply_eq _, one_mul] at he'
  exact he'

private theorem observable_reindex {I S : Type*} [Fintype I] [Fintype S] (e : I ≃ S)
    (j : I → Direction D) :
    let f := e.arrowCongr (Equiv.refl (Fin D))
    (indexedObservable ((e.arrowCongr (Equiv.refl (Direction D))) j)).submatrix f f =
      indexedObservable j := by
  intro f
  ext u v
  simp only [indexedObservable, Matrix.submatrix_apply]
  rw [← e.prod_comp]
  simp [f, Equiv.arrowCongr_apply]

private theorem energy_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (c : Cut G) (e : I ≃ c.SelectedEdge) (A : SiteRows G D p) (U U' : Finset V) :
    let f := e.arrowCongr (Equiv.refl (Fin D))
    c.observedErrorAt A U U' = ∑ j : I → Direction D,
      ‖(((c.selectedState A U').submatrix f f - (c.selectedState A U).submatrix f f) *
        indexedObservable j).trace‖ ^ 2 := by
  classical
  intro f
  rw [Cut.observedErrorAt, ← (e.arrowCongr (Equiv.refl (Direction D))).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.trace_submatrix_equiv f, ← Matrix.submatrix_mul_equiv _ _ f f f,
    Matrix.submatrix_sub, Cut.selectedProduct, observable_reindex]
  rfl

theorem inactive_observed_eq [NeZero D] (hx : x ∉ c.removed) (hs : x ∉ sites c)
    (A : SiteRows G D p) (U U' : Finset V) (hu : x ∉ U) (hu' : x ∉ U')
    (ht : ((c.fullDeletion x).cutGram A U).trace ≠ 0)
    (ht' : ((c.fullDeletion x).cutGram A U').trace ≠ 0) :
    c.observedErrorAt A U U' = (c.child x ∅ true).observedErrorAt A U U' := by
  classical
  rw [energy_reindex c (parentEdge hx hs), energy_reindex _ (childEdge hx)]
  rw [parent_marginal hx hs A U hu ht, parent_marginal hx hs A U' hu' ht',
    child_marginal hx A U, child_marginal hx A U']

/-- An inactive vertex not carrying a selected edge can be removed before
applying the local recursion, without weakening the desired bound. -/
theorem inactive_mean_eq [NeZero D] (hp : 1 < p) (hx : x ∉ c.removed) (hs : x ∉ sites c)
    (U U' : Finset V) (hu : x ∉ U) (hu' : x ∉ U') :
    c.gaussianErrorMean (D := D) (p := p) U U' =
      (c.child x ∅ true).gaussianErrorMean (D := D) (p := p) U U' := by
  apply integral_congr_ae
  filter_upwards [Cut.gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with z hz
  exact inactive_observed_eq hx hs _ U U' hu hu' (hz _ _) (hz _ _)

end PEPSProofs.LowCorner
