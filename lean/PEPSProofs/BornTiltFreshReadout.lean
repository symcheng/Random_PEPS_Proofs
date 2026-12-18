import PEPSProofs.BornTiltExterior
import PEPSProofs.BornTiltGammaStep

/-! The actual Born insertion ratio as a fresh Gaussian probe on native
virtual labels, with either a traced physical register or a fixed outcome. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- A physical basis vector selecting a single outcome. -/
def bornBasisVector (u : Fin p) : Fin p → ℂ := fun s ↦ if s = u then 1 else 0

/-- The readout traces the physical register unless the history selects a row. -/
def bornSiteProfile (H : Finset V) (y : H → Fin p) (v : V) : Option (Fin p → ℂ) :=
  if h : v ∈ H then some (bornBasisVector (y ⟨v, h⟩)) else none

omit [Fintype V] in
theorem bornSiteProfile_unit (H : Finset V) (y : H → Fin p) (v : V)
    (φ : Fin p → ℂ) (h : bornSiteProfile H y v = some φ) : ∑ s, Complex.normSq (φ s) = 1 := by
  by_cases hv : v ∈ H
  · rw [bornSiteProfile, dite_eq_left hv, Option.some.injEq] at h
    subst φ
    simp only [bornBasisVector, apply_ite Complex.normSq, Complex.normSq_one, Complex.normSq_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [bornSiteProfile, hv] at h

/-- A fresh probe with original `p` rows or with a prescribed unit-vector
projection. The projected probe uses the one-row normalization. -/
def bornSiteProbe {I : Type*} [Fintype I] (τ : Matrix I I ℂ)
    (φ : Option (Fin p → ℂ)) (a : Sample (Fin p × I)) : ℝ :=
  match φ with
  | none => gaussianProbeTrace τ a
  | some u => gaussianProbeTrace τ (gaussianCollapsePhysical u a)

private theorem collapse_basis_coordinate {I : Type*} [Fintype I] (u : Fin p)
    (a : Sample (Fin p × I)) (s : Fin 1) (i : I) :
    coordinate (s, i) (gaussianCollapsePhysical (bornBasisVector u) a) = coordinate (u, i) a := by
  rw [coordinate_gaussianCollapsePhysical]
  simp only [bornBasisVector, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The normalized cavity is independent of the tensor at its hole, also
when arbitrary other sites have selected physical outcomes. -/
theorem bornDefectActivity_split_fresh (H : Finset V) (y : H → Fin p)
    (U : Finset V) (v : V) (hv : v ∉ U) (r : gaussianGraphOutsideSamples G D p v)
    (a : gaussianGraphSiteSample G D p v) :
    let e := gaussianGraphSplit G D p v
    let A := bornDefectRows (gaussianGraphRows (e.symm (r, a))) H y
    let A₀ := bornDefectRows (gaussianGraphRows (e.symm (r, 0))) H y
    activityOperators A U = activityOperators A₀ U := by
  intro e A A₀
  funext w
  by_cases hw : w = v
  · subst w
    simp [activityOperators, hv]
  · have hEq : e.symm (r, a) w = e.symm (r, 0) w :=
      (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, a) ⟨w, hw⟩).trans
        (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, 0) ⟨w, hw⟩).symm
    have hRows : gaussianGraphRows (e.symm (r, a)) w = gaussianGraphRows (e.symm (r, 0)) w := by
      funext s i
      simp only [gaussianGraphRows, hEq]
    simp only [activityOperators, activeGram, bornDefectRows, A, A₀, hRows]

/-- The actual insertion ratio as a probe after any virtual reindexing. -/
theorem bornDefectInsertion_split_fresh [NeZero p] {I : Type*} [Fintype I] (hD : D ≠ 0)
    (H : Finset V) (y : H → Fin p) (U : Finset V) (v : V) (hv : v ∉ U)
    (e : SiteIndex G D v ≃ I) (r : gaussianGraphOutsideSamples G D p v)
    (a : gaussianGraphSiteSample G D p v) :
    let σ := gaussianGraphSplit G D p v
    let A := bornDefectRows (gaussianGraphRows (σ.symm (r, a))) H y
    let A₀ := bornDefectRows (gaussianGraphRows (σ.symm (r, 0))) H y
    let reindex := ((Equiv.refl (Fin p)).prodCongr ((Fintype.equivFin (SiteIndex G D v)).symm.trans e))
    partialContraction A (insert v U) / partialContraction A U =
      bornSiteProbe ((cavityState (activityOperators A₀ U) v).submatrix e.symm e.symm)
        (bornSiteProfile H y v) (reindexSample reindex a) := by
  classical
  intro σ A A₀ reindex
  let b := reindexSample reindex a
  have hFresh : σ.symm (r, a) v = a :=
    splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D p) v (r, a)
  have hcoord (s : Fin p) (i : I) : gaussianGraphRows (σ.symm (r, a)) v s (e.symm i) = coordinate (s, i) b := by
    simp only [gaussianGraphRows, hFresh, b, coordinate_reindexSample]
    rfl
  have hτ := bornDefectActivity_split_fresh H y U v hv r a
  rw [activity_readout_eq_cavityTrace A U v hv hD,
    ← Matrix.trace_submatrix_equiv e.symm (cavityState (activityOperators A U) v * activeGram A v),
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  change ((cavityState (activityOperators A U) v).submatrix e.symm e.symm *
    (activeGram A v).submatrix e.symm e.symm).trace.re = _
  rw [show activityOperators A U = activityOperators A₀ U from hτ]
  by_cases hH : v ∈ H
  · rw [bornSiteProfile, dite_eq_left hH, bornSiteProbe, gaussianProbeTrace]
    have hg : (activeGram A v).submatrix e.symm e.symm =
        gaussianProbeMatrix (gaussianCollapsePhysical (bornBasisVector (y ⟨v, hH⟩)) b) := by
      ext i j
      rw [Matrix.submatrix_apply, show activeGram A v (e.symm i) (e.symm j) = _ from
          bornDefectRows_gram (NeZero.ne p) _ H y ⟨v, hH⟩ (e.symm i) (e.symm j), gaussianProbeMatrix_apply]
      simp only [gaussianSiteEntry, Nat.cast_one, inv_one, Fin.sum_univ_one, one_mul, collapse_basis_coordinate,
        hcoord]
    rw [hg]
  · rw [bornSiteProfile, dite_eq_right hH, bornSiteProbe, gaussianProbeTrace]
    have hg : (activeGram A v).submatrix e.symm e.symm = gaussianProbeMatrix b := by
      ext i j
      simp only [A, Matrix.submatrix_apply, activeGram, Matrix.of_apply, bornDefectRows, dite_eq_right hH,
        gaussianProbeMatrix_apply, gaussianSiteEntry, hcoord]
    rw [hg]

/-- A fresh hole can be set to zero without changing positivity of the
partially active contraction with a fixed sharp history. -/
theorem bornDefectContraction_ae_pos_outside (hD : D ≠ 0) (hp : p ≠ 0)
    (H : Finset V) (y : H → Fin p) (U : Finset V) (v : V) (hv : v ∉ U) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      let σ := gaussianGraphSplit G D p v
      let A₀ := bornDefectRows (gaussianGraphRows (σ.symm (r, 0))) H y
      0 < partialContraction A₀ U := by
  let σ := gaussianGraphSplit G D p v
  let F (z : gaussianGraphSamples G D p) := partialContraction (bornDefectRows (gaussianGraphRows z) H y) U
  have hMP := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v).symm σ
  have hμ : ∀ᵐ z ∂gaussianGraphLaw G D p, 0 < F z :=
    (gaussianGraph_bornDefect_ae_pos (G := G) hD hp H y).mono (fun _ hz ↦ hz U)
  have hprod := hMP.quasiMeasurePreserving.ae hμ
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with r hr
  obtain ⟨a, ha⟩ := hr.exists
  have hEq : F (σ.symm (r, a)) = F (σ.symm (r, 0)) := by
    unfold F partialContraction
    rw [show activityOperators _ U = _ from bornDefectActivity_split_fresh H y U v hv r a]
  change 0 < F (σ.symm (r, 0))
  rw [← hEq]
  exact ha

/-- Common outside realizations have trace-one normalized cavities for a
fixed history, regardless of the fresh tensor at the hole. -/
theorem bornDefectCavity_trace_one_ae_outside (hD : D ≠ 0) (hp : p ≠ 0)
    (H : Finset V) (y : H → Fin p) (U : Finset V) (v : V) (hv : v ∉ U) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      let σ := gaussianGraphSplit G D p v
      let A₀ := bornDefectRows (gaussianGraphRows (σ.symm (r, 0))) H y
      (cavityState (activityOperators A₀ U) v).trace = 1 :=
  (bornDefectContraction_ae_pos_outside hD hp H y U v hv).mono
    (fun _ hr ↦ activity_cavityState_trace_one _ _ _ hv hr.ne')

end PEPSProofs.ReadoutBorn
