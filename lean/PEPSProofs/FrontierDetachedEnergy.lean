import PEPSProofs.FrontierDetached
import PEPSProofs.FrontierInactiveReadout
import Mathlib.MeasureTheory.Integral.Prod

/-! Coordinate energy factors at a detached selected root. -/

open scoped Matrix Kronecker
open MeasureTheory

namespace PEPSProofs.FrontierFive.Cut

open FrontierTracelessBasis

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

def splitSelectedLabels (c : Cut G) (v : V) : (c.SelectedEdge → Direction D) ≃
    (c.RootSelectedEdge v → Direction D) × (c.OtherSelectedEdge v → Direction D) :=
  (Equiv.arrowCongr (c.splitSelectedDomain v).symm (Equiv.refl (Direction D))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem product_coordinate_energy {I J K A B C : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
    (e : J × K ≃ I) (labels : A ≃ B × C)
    (M : Matrix I I ℂ) (P : A → Matrix I I ℂ)
    (R : Matrix J J ℂ) (S : Matrix K K ℂ)
    (Q : B → Matrix J J ℂ) (T : C → Matrix K K ℂ)
    (hM : M.submatrix e e = R ⊗ₖ S)
    (hP : ∀ a, (P a).submatrix e e = Q (labels a).1 ⊗ₖ T (labels a).2) :
    (∑ a, ‖(M * P a).trace‖ ^ 2) =
      (∑ b, ‖(R * Q b).trace‖ ^ 2) * (∑ c, ‖(S * T c).trace‖ ^ 2) := by
  classical
  let f b := ‖(R * Q b).trace‖ ^ 2
  let g c := ‖(S * T c).trace‖ ^ 2
  change _ = (∑ b, f b) * (∑ c, g c)
  have hpoint (a : A) : ‖(M * P a).trace‖ ^ 2 = f (labels a).1 * g (labels a).2 := by
    change _ = ‖(R * Q (labels a).1).trace‖ ^ 2 * ‖(S * T (labels a).2).trace‖ ^ 2
    rw [← Matrix.trace_submatrix_equiv e, ← Matrix.submatrix_mul_equiv M (P a) e e e,
      hM, hP, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, norm_mul, mul_pow]
  calc
    _ = ∑ a, f (labels a).1 * g (labels a).2 := Finset.sum_congr rfl (fun a _ ↦ hpoint a)
    _ = ∑ q : B × C, f q.1 * g q.2 := labels.sum_comp (fun q ↦ f q.1 * g q.2)
    _ = _ := (Fintype.sum_prod_type' (fun b c ↦ f b * g c)).trans (Fintype.sum_mul_sum f g).symm

open Classical in
set_option maxHeartbeats 750000 in
theorem observedErrorAt_of_detached_factor (c : Cut G) (v : V) (A : SiteRows G D p) (U U' : Finset V)
    (R : Matrix (c.RootSelectedEdge v → Fin D) (c.RootSelectedEdge v → Fin D) ℂ)
    (S : Matrix (c.OtherSelectedEdge v → Fin D) (c.OtherSelectedEdge v → Fin D) ℂ)
    (h : ((c.selectedState A U') - c.selectedState A U).submatrix
      (c.splitSelectedFrontier v).symm (c.splitSelectedFrontier v).symm = R ⊗ₖ S) :
    c.observedErrorAt A U U' = (∑ a : c.RootSelectedEdge v → Direction D,
      ‖(R * indexedObservable a).trace‖ ^ 2) * (∑ b : c.OtherSelectedEdge v → Direction D,
      ‖(S * indexedObservable b).trace‖ ^ 2) := by
  classical
  exact product_coordinate_energy (c.splitSelectedFrontier v).symm (c.splitSelectedLabels v)
    (c.selectedState A U' - c.selectedState A U) c.selectedProduct R S indexedObservable indexedObservable
    h (c.selectedProduct_at_root v)

set_option maxHeartbeats 2000000 in
theorem selectedState_detached_active_sub (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) (U U' : Finset V) (h : c.freshNeighbors x = ∅)
    (hU : x ∈ U) (hU' : x ∈ U')
    (hchild : ((c.fullDeletion x).cutGram A U).trace ≠ 0)
    (hchild' : ((c.fullDeletion x).cutGram A U').trace ≠ 0) :
    let Φ := bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A))
    let R := (Φ 1).trace⁻¹ • Φ 1
    let e := (c.splitDeletionSelected (D := D) x hx).symm
    let S := fun W ↦ Matrix.partialTraceLeft (((c.fullDeletion x).selectedState A W).submatrix e e)
    (c.selectedState A U' - c.selectedState A U).submatrix
      (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm = R ⊗ₖ (S U' - S U) := by
  classical
  intro Φ R e S
  have hpart (W : Finset V) (hw : x ∈ W) (hcut : ((c.fullDeletion x).cutGram A W).trace ≠ 0) :
      (c.selectedState A W).submatrix (c.splitSelectedFrontier x).symm
        (c.splitSelectedFrontier x).symm = R ⊗ₖ S W := by
    have h := c.selectedState_detached_factor x hx A W h hcut
    dsimp only at h
    rw [h, c.selectedRootBath_active x hx A W hw]
  change (c.selectedState A U').submatrix (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm -
    (c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm = _
  rw [hpart U hU hchild, hpart U' hU' hchild']
  ext ⟨i, s⟩ ⟨j, t⟩
  simp only [Matrix.sub_apply, Matrix.kronecker_apply, mul_sub]

theorem named_coordinate_energy_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (M : Matrix (J → Fin D) (J → Fin D) ℂ) :
    let E := e.arrowCongr (Equiv.refl (Fin D))
    (∑ a : I → Direction D, ‖(M.submatrix E E * indexedObservable a).trace‖ ^ 2) =
      ∑ b : J → Direction D, ‖(M * indexedObservable b).trace‖ ^ 2 := by
  intro E
  let F := e.arrowCongr (Equiv.refl (Direction D))
  calc
    _ = ∑ a : I → Direction D, ‖(M * indexedObservable (F a)).trace‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      have h := indexedObservable_submatrix e a
      rw [← Matrix.trace_submatrix_equiv E (M * indexedObservable (F a)),
        ← Matrix.submatrix_mul_equiv M (indexedObservable (F a)) E E E, h]
    _ = _ := F.sum_comp (fun b ↦ ‖(M * indexedObservable b).trace‖ ^ 2)

open Classical in
set_option maxHeartbeats 1800000 in
/-- With no fresh labels the selected child coordinates are exactly the old
selected spectator coordinates. -/
theorem detachedSpectator_coordinate_energy (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (h : c.freshNeighbors x = ∅) (A : SiteRows G D p) (U U' : Finset V) :
    let E := (c.splitDeletionSelected (D := D) x hx).symm
    let S W := Matrix.partialTraceLeft (((c.fullDeletion x).selectedState A W).submatrix E E)
    (∑ a : c.OtherSelectedEdge x → Direction D, ‖((S U' - S U) * indexedObservable a).trace‖ ^ 2) =
      (c.fullDeletion x).observedErrorAt A U U' := by
  classical
  let _ := c.freshEdge_isEmpty_of_freshNeighbors_empty x h
  intro E S
  let d := c.fullDeletion x
  let e : c.OtherSelectedEdge x ≃ d.SelectedEdge :=
    (c.deletionSelectedOtherEquiv x hx).symm.trans (Equiv.subtypeUnivEquiv (fun j hj ↦
      isEmptyElim (c.deletionSelectedFreshEquiv x hx ⟨j, hj⟩)))
  let F := e.arrowCongr (Equiv.refl (Fin D))
  have hEF (a : c.FreshEdge x → Fin D) (k : c.OtherSelectedEdge x → Fin D) : E (a, k) = F k := by
    apply (c.splitDeletionSelected (D := D) x hx).injective
    rw [(c.splitDeletionSelected (D := D) x hx).apply_symm_apply]
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · funext t
      change k t = F k (e t)
      change k t = k (e.symm (e t))
      rw [e.symm_apply_apply]
  have hS (W : Finset V) : S W = (d.selectedState A W).submatrix F F := by
    ext i j
    change (∑ a : c.FreshEdge x → Fin D, d.selectedState A W (E (a, i)) (E (a, j))) =
      d.selectedState A W (F i) (F j)
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact congrArg₂ (d.selectedState A W) (hEF _ i) (hEF _ j)
  let M := d.selectedState A U' - d.selectedState A U
  have hSub : S U' - S U = M.submatrix F F := by
    rw [hS, hS]
    rfl
  rw [hSub]
  change (∑ a : c.OtherSelectedEdge x → Direction D, ‖(M.submatrix F F * indexedObservable a).trace‖ ^ 2) =
    ∑ a : d.SelectedEdge → Direction D, ‖(M * indexedObservable a).trace‖ ^ 2
  exact named_coordinate_energy_reindex e M

open Classical in
noncomputable def detachedChannelEnergy (c : Cut G) (x : V)
    (C : Matrix ((c.RootOpenEdge x → Fin D) × Fin p) (c.FreshEdge x → Fin D) ℂ) : ℝ :=
  let Φ := bathChannel (c.selectedRootRows x C)
  let R := (Φ 1).trace⁻¹ • Φ 1
  ∑ j : c.RootSelectedEdge x → Direction D, ‖(R * indexedObservable j).trace‖ ^ 2

noncomputable def detachedRootEnergy (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (A : SiteRows G D p) : ℝ :=
  c.detachedChannelEnergy x (c.activeRootChannelRows x hx A)

noncomputable def gaussianDetachedRootEnergy (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (a : gaussianGraphSiteSample G D p x) : ℝ :=
  c.detachedRootEnergy x hx (gaussianGraphRows ((gaussianGraphSplit G D p x).symm (0, a)))

set_option maxHeartbeats 1000000 in
theorem detachedRootEnergy_split (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (r : gaussianGraphOutsideSamples G D p x) (a : gaussianGraphSiteSample G D p x) :
    c.detachedRootEnergy x hx (gaussianGraphRows ((gaussianGraphSplit G D p x).symm (r, a))) =
      c.gaussianDetachedRootEnergy x hx a := by
  let e := gaussianGraphSplit G D p x
  have hrows : gaussianGraphRows (e.symm (r, a)) x = gaussianGraphRows (e.symm (0, a)) x := by
    have ha := splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D p) x (r, a)
    have hb := splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D p) x (0, a)
    funext s i
    exact congrArg (QICLean.ComplexGaussian.coordinate (s, Fintype.equivFin _ i)) (ha.trans hb.symm)
  have hChannel : c.activeRootChannelRows x hx (gaussianGraphRows (e.symm (r, a))) =
      c.activeRootChannelRows x hx (gaussianGraphRows (e.symm (0, a))) := by
    ext u i
    simp only [activeRootChannelRows, Matrix.of_apply, hrows]
  exact congrArg (c.detachedChannelEnergy x) hChannel

set_option maxHeartbeats 1500000 in
theorem gaussianErrorMean_detached_eq [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (h : c.freshNeighbors x = ∅) (hp : 1 < p) (U U' : Finset V) (hU : x ∈ U) (hU' : x ∈ U') :
    c.gaussianErrorMean (D := D) (p := p) U U' =
      (∫ a, c.gaussianDetachedRootEnergy x hx a ∂gaussianGraphSiteLaw G D p x) *
        (c.child x ∅ true).gaussianErrorMean (D := D) (p := p) U U' := by
  classical
  let e := gaussianGraphSplit G D p x
  let d := c.fullDeletion x
  let μ := gaussianGraphLaw G D p
  let μr := gaussianGraphOutsideLaw G D p x
  let μa := gaussianGraphSiteLaw G D p x
  let f (z : gaussianGraphSamples G D p) := c.observedErrorAt (gaussianGraphRows z) U U'
  let g (z : gaussianGraphSamples G D p) := d.observedErrorAt (gaussianGraphRows z) U U'
  let rError r := g (e.symm (r, 0))
  let aError := c.gaussianDetachedRootEnergy (D := D) (p := p) x hx
  have hd : x ∈ d.removed := by
    change x ∈ insert x c.removed
    exact Finset.mem_insert_self _ _
  have hg (r : gaussianGraphOutsideSamples G D p x) (a : gaussianGraphSiteSample G D p x) :
      g (e.symm (r, a)) = rError r := by
    dsimp only [g, rError, observedErrorAt]
    rw [d.gaussianSelectedState_split_deleted U x hd r a 0,
      d.gaussianSelectedState_split_deleted U' x hd r a 0]
  have hMP := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) x).symm e
  have hgInt : (∫ z, g z ∂μ) = ∫ r, rError r ∂μr := by
    rw [← hMP.integral_comp' g]
    calc
      _ = ∫ z : gaussianGraphOutsideSamples G D p x × gaussianGraphSiteSample G D p x,
          rError z.1 * (fun _ : gaussianGraphSiteSample G D p x ↦ (1 : ℝ)) z.2 ∂μr.prod μa := by
        apply integral_congr_ae
        exact ae_of_all _ fun ⟨r, a⟩ ↦ (hg r a).trans (mul_one _).symm
      _ = _ := (integral_prod_mul rError (fun _ ↦ (1 : ℝ))).trans (by simp)
  have hpos := gaussianCut_trace_ne_zero_ae (G := G) (D := D) (p := p) (NeZero.ne D) hp
  have hAlmost : ∀ᵐ z ∂μr.prod μa, f (e.symm z) = rError z.1 * aError z.2 := by
    have hpos' := hMP.quasiMeasurePreserving.ae hpos
    filter_upwards [hpos'] with z hz
    let A := gaussianGraphRows (e.symm z)
    have hFactor := c.selectedState_detached_active_sub x hx A U U' h hU hU' (hz d U) (hz d U')
    dsimp only at hFactor
    have hEnergy := c.observedErrorAt_of_detached_factor x A U U' _ _ hFactor
    have hChild := c.detachedSpectator_coordinate_energy x hx h A U U'
    change c.observedErrorAt A U U' = _
    rw [hEnergy, hChild]
    change c.detachedRootEnergy x hx A * g (e.symm z) = _
    rw [hg, c.detachedRootEnergy_split]
    exact mul_comm _ _
  have hEqChild : d = c.child x ∅ true := by simp only [d, fullDeletion, h]
  change (∫ z, f z ∂μ) = (∫ a, aError a ∂μa) * _
  rw [← hMP.integral_comp' f, integral_congr_ae hAlmost, integral_prod_mul, ← hgInt, mul_comm]
  rw [← hEqChild]
  rfl

theorem observedErrorMean_detached_eq (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (h : c.freshNeighbors x = ∅) (hp : 1 < p) (U U' : Finset V) (hU : x ∈ U) (hU' : x ∈ U') :
    c.observedErrorMean (p := p) U U' =
      (∫ a, c.gaussianDetachedRootEnergy x hx a ∂gaussianGraphSiteLaw G 5 p x) *
        (c.child x ∅ true).observedErrorMean (p := p) U U' :=
  c.gaussianErrorMean_detached_eq (D := 5) x hx h hp U U' hU hU'

end PEPSProofs.FrontierFive.Cut
