import PEPSProofs.GraphGaussian
import PEPSProofs.FrontierCutLaw
import PEPSProofs.ProjectedGaussianMoments
import PEPSProofs.ProjectorReadout
import QICLean.Analysis.RectangularTraceNorm
import QICLean.Analysis.RectangularTraceNormAlgebra
import QICLean.Analysis.RectangularTraceNormTopology
import Mathlib.MeasureTheory.Integral.Pi

/-! Independent projected physical rows and the conditional law of a fresh
cavity insertion for a fixed cluster. -/

namespace PEPSProofs

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators Matrix ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

variable {p : ℕ}

private def selectFirstPhysical [NeZero p] (x : Sample (Fin p)) : Sample (Fin 1) :=
  WithLp.toLp 2 fun j => x (0, j.2)

private theorem selectFirstPhysical_measurePreserving [NeZero p] :
    MeasurePreserving (selectFirstPhysical (p := p)) (law (Fin p)) (law (Fin 1)) := by
  let γ := gaussianReal 0 1
  let μ := Measure.pi fun _ : Fin p × Fin 2 => γ
  let ν := Measure.pi fun _ : Fin 1 × Fin 2 => γ
  let select (x : (Fin p × Fin 2) → ℝ) (j : Fin 1 × Fin 2) := x (0, j.2)
  have hm : Measurable select := by unfold select; fun_prop
  have hmap : μ.map select = ν := by
    symm
    apply Measure.pi_eq
    intro t ht
    let u (j : Fin p × Fin 2) : Set ℝ := if j.1 = 0 then t (0, j.2) else Set.univ
    have hpre : select ⁻¹' Set.univ.pi t = Set.univ.pi u := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, select]
      constructor
      · intro h ⟨j, i⟩
        by_cases hj : j = 0
        · subst j
          simpa [u] using h (0, i)
        · simp [u, hj]
      · intro h ⟨j, i⟩
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        simpa [u] using h (0, i)
    rw [Measure.map_apply hm (.univ_pi ht), hpre]
    simp only [μ, Measure.pi_pi, Fintype.prod_prod_type]
    rw [Finset.prod_eq_single (0 : Fin p)]
    · simp [u]
    · intro s _ hs
      simp [u, hs]
    · simp
  have hlift : Measurable (WithLp.toLp 2 : ((Fin p × Fin 2) → ℝ) → Sample (Fin p)) := by fun_prop
  have hselect : Measurable (selectFirstPhysical (p := p)) := by unfold selectFirstPhysical; fun_prop
  refine ⟨hselect, ?_⟩
  change (stdGaussian (Sample (Fin p))).map selectFirstPhysical = stdGaussian (Sample (Fin 1))
  rw [← map_pi_eq_stdGaussian, Measure.map_map hselect hlift]
  change μ.map (WithLp.toLp 2 ∘ select) = _
  rw [← Measure.map_map (by fun_prop) hm, hmap]
  exact map_pi_eq_stdGaussian

private def rotatePhysicalColumn (U : Matrix.unitaryGroup (Fin p) ℂ) :
    Sample (Fin p) ≃ₗᵢ[ℝ] Sample (Fin p) :=
  (QICLean.HaarProjection.sampleEquiv.trans (QICLean.HaarProjection.starAction U)).trans
    QICLean.HaarProjection.sampleEquiv.symm

private theorem rotatePhysicalColumn_measurePreserving (U : Matrix.unitaryGroup (Fin p) ℂ) :
    MeasurePreserving (rotatePhysicalColumn U) (law (Fin p)) (law (Fin p)) :=
  ⟨(rotatePhysicalColumn U).continuous.measurable, stdGaussian_map (rotatePhysicalColumn U)⟩

private def collapsePhysicalColumn (φ : Fin p → ℂ) (x : Sample (Fin p)) : Sample (Fin 1) :=
  QICLean.HaarProjection.sampleEquiv.symm (WithLp.toLp 2 fun _ =>
    ∑ s, star (φ s) * (QICLean.HaarProjection.sampleEquiv x) s)

private theorem coordinate_eq_complexSample {ι : Type*} [Fintype ι] (y : Sample ι) (s : ι) :
    coordinate s y = (Real.sqrt 2 : ℂ)⁻¹ * QICLean.HaarProjection.sampleEquiv y s := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (QICLean.HaarProjection.coordinate_eq y) s

private theorem coordinate_collapsePhysicalColumn (φ : Fin p → ℂ) (x : Sample (Fin p))
    (j : Fin 1) :
    coordinate j (collapsePhysicalColumn φ x) = ∑ s, star (φ s) * coordinate s x := by
  simp only [coordinate_eq_complexSample, collapsePhysicalColumn, LinearIsometryEquiv.apply_symm_apply,
    PiLp.toLp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem collapsePhysicalColumn_measurePreserving [NeZero p] (φ : Fin p → ℂ)
    (hφ : ∑ s, Complex.normSq (φ s) = 1) :
    MeasurePreserving (collapsePhysicalColumn φ) (law (Fin p)) (law (Fin 1)) := by
  open QICLean.HaarProjection in
  let ψ : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 φ
  have hψ : ‖ψ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simpa only [ψ, PiLp.toLp_apply, Complex.sq_norm, one_pow] using hφ
  let e : EuclideanSpace ℂ (Fin p) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨U, hu⟩ := exists_unitary_mulVec_eq he hψ
  have hcol (s : Fin p) : (U : Matrix (Fin p) (Fin p) ℂ) s 0 = φ s := by
    simpa [e, ψ, Matrix.col_apply] using congrFun hu s
  have hEq (x : Sample (Fin p)) : collapsePhysicalColumn φ x =
      selectFirstPhysical (rotatePhysicalColumn U x) := by
    apply QICLean.HaarProjection.sampleEquiv.injective
    ext j
    have hs (y : Sample (Fin p)) :
        (QICLean.HaarProjection.sampleEquiv (selectFirstPhysical y)) j =
          (QICLean.HaarProjection.sampleEquiv y) 0 := rfl
    rw [hs]
    simp only [collapsePhysicalColumn, rotatePhysicalColumn, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.trans_apply, PiLp.toLp_apply]
    change _ = (QICLean.HaarProjection.starAction U
      (QICLean.HaarProjection.sampleEquiv x)).ofLp 0
    rw [QICLean.HaarProjection.ofLp_starAction]
    simp only [Matrix.star_eq_conjTranspose, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, hcol]
  have hFun : collapsePhysicalColumn φ = selectFirstPhysical ∘ rotatePhysicalColumn U := funext hEq
  rw [hFun]
  exact selectFirstPhysical_measurePreserving.comp (rotatePhysicalColumn_measurePreserving U)

/-- The original physical row is contracted against the prescribed unit vector,
retaining the virtual columns and one physical index. -/
def gaussianCollapsePhysical {ι : Type*} [Fintype ι] (φ : Fin p → ℂ)
    (x : Sample (Fin p × ι)) : Sample (Fin 1 × ι) :=
  gaussianArrayOfColumns fun i => collapsePhysicalColumn φ (gaussianArrayColumns x i)

theorem coordinate_gaussianCollapsePhysical {ι : Type*} [Fintype ι] (φ : Fin p → ℂ)
    (x : Sample (Fin p × ι)) (s : Fin 1) (i : ι) :
    coordinate (s, i) (gaussianCollapsePhysical φ x) =
      ∑ a, star (φ a) * coordinate (a, i) x := by
  have h : coordinate (s, i) (gaussianCollapsePhysical φ x) =
      coordinate s (collapsePhysicalColumn φ (gaussianArrayColumns x i)) := by
    simp only [coordinate_apply, gaussianCollapsePhysical, gaussianArrayOfColumns]
  rw [h, coordinate_collapsePhysicalColumn]
  simp only [coordinate_apply, gaussianArrayColumns]

/-- Standard circular complex variance and independence of the virtual coordinates
are preserved by a fixed unit physical projection. -/
theorem gaussianCollapsePhysical_measurePreserving {ι : Type*} [Fintype ι] [NeZero p] (φ : Fin p → ℂ)
    (hφ : ∑ s, Complex.normSq (φ s) = 1) :
    MeasurePreserving (gaussianCollapsePhysical (ι := ι) φ) (law (Fin p × ι))
      (law (Fin 1 × ι)) :=
  (gaussianArrayOfColumns_measurePreserving (ι := ι) 1).comp
    ((measurePreserving_pi _ _ (fun _ : ι => collapsePhysicalColumn_measurePreserving φ hφ)).comp
      (gaussianArrayColumns_measurePreserving (ι := ι) p))

namespace FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} [NeZero p]

private abbrev ProbeIndex (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V) :=
  Fin (Fintype.card (SiteIndex G D v))

/-- Under the original product law, projecting the physical row at one fixed
site preserves its independence from the original samples at every other site. -/
theorem gaussianProjectedFresh_measurePreserving (c : Cut G)
    (φ : c.removed → Fin p → ℂ) (v : c.removed) (hφ : ∑ s, Complex.normSq (φ v s) = 1) :
    MeasurePreserving (fun x : gaussianGraphSamples G D p =>
      ((gaussianGraphSplit G D p v.1 x).1, gaussianCollapsePhysical (φ v) (x v.1)))
      (gaussianGraphLaw G D p)
      ((gaussianGraphOutsideLaw G D p v.1).prod (law (Fin 1 × ProbeIndex G D v.1))) :=
  ((MeasurePreserving.id (gaussianGraphOutsideLaw G D p v.1)).prod
    (gaussianCollapsePhysical_measurePreserving (φ v) hφ)).comp
      (gaussianGraphSplit_measurePreserving v.1)

/-- Padded projected site rows on the original independent Gaussian sample space. -/
def projectedGaussianRows (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (x : gaussianGraphSamples G D p) : SiteRows G D p :=
  c.projectedSiteRows (gaussianGraphRows x) φ

private theorem projectedGaussianRows_fresh_off (c : Cut G) (φ : c.removed → Fin p → ℂ)
    {v : V} (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v)
    (w : V) (hw : w ≠ v) :
    c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, a)) w =
      c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, b)) w := by
  have h_eq : (gaussianGraphSplit G D p v).symm (r, a) w =
      (gaussianGraphSplit G D p v).symm (r, b) w :=
    (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, a) ⟨w, hw⟩).trans
      (splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D p) v (r, b) ⟨w, hw⟩).symm
  funext s i
  by_cases hx : w ∈ c.removed
  · simp only [projectedGaussianRows, projectedSiteRows_removed c _ φ ⟨w, hx⟩,
      gaussianGraphRows, h_eq]
  · simp only [projectedGaussianRows, projectedSiteRows_remaining c _ φ ⟨w, hx⟩,
      gaussianGraphRows, h_eq]

private theorem projectedGaussianActivity_fresh_off (c : Cut G) (φ : c.removed → Fin p → ℂ)
    {v : V} (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v)
    (U : Finset V) (w : V) (hw : w ≠ v) :
    activityOperators (c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, a))) U w =
      activityOperators (c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, b))) U w := by
  simp only [activityOperators, activeGram, c.projectedGaussianRows_fresh_off φ r a b w hw]

private theorem projectedGaussianActivity_fresh (c : Cut G) (φ : c.removed → Fin p → ℂ)
    {v : V} (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v)
    (U : Finset V) (hv : v ∉ U) :
    activityOperators (c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, a))) U =
      activityOperators (c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, b))) U := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [activityOperators, hv, ite_false]
  · exact c.projectedGaussianActivity_fresh_off φ r a b U w hw

/-- With the other tensors held fixed, a fresh insertion reads an ordinary
covariance, or a one-row covariance divided by the original physical dimension. -/
def projectedGaussianFreshProbe (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (v : V) (τ : Matrix (ProbeIndex G D v) (ProbeIndex G D v) ℂ)
    (a : gaussianGraphSiteSample G D p v) : ℝ :=
  if h : v ∈ c.removed then (p : ℝ)⁻¹ * gaussianProbeTrace τ (gaussianCollapsePhysical (φ ⟨v, h⟩) a)
  else gaussianProbeTrace τ a

private theorem projectedGaussianGram_reindex (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (x : gaussianGraphSamples G D p) (v : V) :
    let e := (Fintype.equivFin (SiteIndex G D v)).symm
    (activeGram (c.projectedGaussianRows φ x) v).submatrix e e =
      if h : v ∈ c.removed then (p : ℝ)⁻¹ • gaussianProbeMatrix
        (gaussianCollapsePhysical (φ ⟨v, h⟩) (x v)) else gaussianProbeMatrix (x v) := by
  intro e
  by_cases hv : v ∈ c.removed
  · rw [dite_eq_left hv]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.smul_apply, projectedGaussianRows,
      projectedSiteGram_removed c _ φ ⟨v, hv⟩, gaussianProbeMatrix_apply, gaussianSiteEntry,
      Complex.real_smul, coordinate_gaussianCollapsePhysical, gaussianGraphRows, e,
      mul_assoc]
  · rw [dite_eq_right hv]
    ext i j
    simp [Matrix.submatrix_apply, projectedGaussianRows, projectedSiteRows_remaining c _ φ ⟨v, hv⟩,
      activeGram, gaussianProbeMatrix_apply, gaussianSiteEntry, gaussianGraphRows, e]

theorem projectedGaussianInsertion_split_fresh (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (U : Finset V) (v : V) (hv : v ∉ U) (hD : D ≠ 0)
    (r : gaussianGraphOutsideSamples G D p v) (a : gaussianGraphSiteSample G D p v) :
    let e := gaussianGraphSplit G D p v
    let A := c.projectedGaussianRows φ (e.symm (r, a))
    let A₀ := c.projectedGaussianRows φ (e.symm (r, 0))
    partialContraction A (insert v U) / partialContraction A U =
      c.projectedGaussianFreshProbe φ v (gaussianGraphCavityState A₀ U v) a := by
  intro e A A₀
  let f := (Fintype.equivFin (SiteIndex G D v)).symm
  have hstate : gaussianGraphCavityState A U v = gaussianGraphCavityState A₀ U v := by
    have h := cavityKernel_congr_off_root v (c.projectedGaussianActivity_fresh_off φ r a 0 U)
    simp only [gaussianGraphCavityState, cavityState, A, A₀, e, h]
  rw [activity_readout_eq_cavityTrace A U v hv hD,
    ← Matrix.trace_submatrix_equiv f (cavityState (activityOperators A U) v * activeGram A v),
    ← Matrix.submatrix_mul_equiv _ _ f f f]
  change (gaussianGraphCavityState A U v * (activeGram A v).submatrix f f).trace.re = _
  rw [hstate, show (activeGram A v).submatrix f f = _ from
    c.projectedGaussianGram_reindex φ (e.symm (r, a)) v]
  have ha : e.symm (r, a) v = a := splitFreshVertex_symm_root
    (A := gaussianGraphSiteSample G D p) v (r, a)
  by_cases hx : v ∈ c.removed
  · simp [projectedGaussianFreshProbe, hx, ha, gaussianProbeTrace,
      Matrix.trace_smul, Complex.real_smul]
  · simp [projectedGaussianFreshProbe, hx, ha, gaussianProbeTrace]

def gaussianHalfBound (n q : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ (-(1 / 2) : ℝ) *
    ∫ x : Sample (Fin q), gaussianColumnMean x ^ (-(1 / 2) : ℝ) ∂law (Fin q)

/-- The uniform conditional inverse-half bound depends only on local dimensions
and whether the fresh physical leg was projected. -/
def projectedGaussianFreshHalfBound (c : Cut G) (D p : ℕ) (v : V) : ℝ :=
  let n := Fintype.card (SiteIndex G D v)
  if v ∈ c.removed then ((p : ℝ)⁻¹) ^ (-(1 / 2) : ℝ) * gaussianHalfBound n 1
  else gaussianHalfBound n p

theorem projectedGaussianFreshProbe_ae_pos (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (v : V) (τ : Matrix (ProbeIndex G D v) (ProbeIndex G D v) ℂ)
    (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    ∀ᵐ a ∂gaussianGraphSiteLaw G D p v, 0 < c.projectedGaussianFreshProbe φ v τ a := by
  by_cases hv : v ∈ c.removed
  · have h := (gaussianCollapsePhysical_measurePreserving (ι := ProbeIndex G D v)
      (φ ⟨v, hv⟩) (hφ ⟨v, hv⟩)).quasiMeasurePreserving.ae
      (gaussianProbeTrace_ae_pos_of_pos (by decide : 0 < 1) τ hτ htr)
    filter_upwards [h] with a ha
    rw [projectedGaussianFreshProbe, dite_eq_left hv]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p))) ha
  · simpa only [projectedGaussianFreshProbe, dite_eq_right hv, gaussianGraphSiteLaw] using
      gaussianProbeTrace_ae_pos_of_pos (NeZero.pos p) τ hτ htr

theorem projectedGaussianFreshProbe_inverse_half (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (v : V) (τ : Matrix (ProbeIndex G D v) (ProbeIndex G D v) ℂ)
    (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    let ν := gaussianGraphSiteLaw G D p v
    let f := fun a => c.projectedGaussianFreshProbe φ v τ a ^ (-(1 / 2) : ℝ)
    Integrable f ν ∧ (∫ a, f a ∂ν) ≤ c.projectedGaussianFreshHalfBound D p v := by
  intro ν f
  by_cases hv : v ∈ c.removed
  · let q := ((p : ℝ)⁻¹) ^ (-(1 / 2) : ℝ)
    let collapse := gaussianCollapsePhysical (ι := ProbeIndex G D v) (φ ⟨v, hv⟩)
    let g := fun x : Sample (Fin 1 × ProbeIndex G D v) => gaussianProbeTrace τ x ^ (-(1 / 2) : ℝ)
    let ν₁ := law (Fin 1 × ProbeIndex G D v)
    have hMP : MeasurePreserving collapse ν ν₁ :=
      gaussianCollapsePhysical_measurePreserving (φ ⟨v, hv⟩) (hφ ⟨v, hv⟩)
    obtain ⟨hint, hb⟩ := gaussianProbeTrace_inverse_half_bound (by decide : 0 < 1) τ hτ htr
    have heq (a) : f a = q * g (collapse a) := by
      have hpos : 0 ≤ gaussianProbeTrace τ (collapse a) :=
        (Complex.nonneg_iff.mp (hτ.trace_mul_nonneg (gaussianProbeMatrix_posSemidef _))).1
      simp only [f, q, g, collapse, projectedGaussianFreshProbe, dite_eq_left hv]
      exact Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg p)) hpos
    have hIntEq : (∫ a, g (collapse a) ∂ν) = ∫ x, g x ∂ν₁ := by
      have hm : AEStronglyMeasurable g (ν.map collapse) := hMP.map_eq.symm ▸ hint.aestronglyMeasurable
      rw [← integral_map hMP.aemeasurable hm, hMP.map_eq]
    rw [show f = (fun a => q * g (collapse a)) from funext heq]
    refine ⟨(hMP.integrable_comp_of_integrable hint).const_mul q, ?_⟩
    rw [integral_const_mul, hIntEq, projectedGaussianFreshHalfBound, ite_eq_left hv]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _)
    simpa only [gaussianHalfBound, Fintype.card_fin, g, ν₁] using hb
  · simpa only [f, ν, projectedGaussianFreshProbe, projectedGaussianFreshHalfBound,
      gaussianHalfBound, dite_eq_right hv, ite_eq_right hv, Fintype.card_fin, gaussianGraphSiteLaw] using
      gaussianProbeTrace_inverse_half_bound (NeZero.pos p) τ hτ htr

/-- Conditional positivity and a uniform negative half moment in the fresh
site, provided the preceding contraction at the fixed outside samples is positive. -/
theorem projectedGaussianInsertion_conditional (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (U : Finset V) (v : V) (hv : v ∉ U) (hD : D ≠ 0)
    (r : gaussianGraphOutsideSamples G D p v)
    (hr : 0 < partialContraction (c.projectedGaussianRows φ
      ((gaussianGraphSplit G D p v).symm (r, 0))) U) :
    let ν := gaussianGraphSiteLaw G D p v
    let R := fun a =>
      let A := c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, a))
      partialContraction A (insert v U) / partialContraction A U
    (∀ᵐ a ∂ν, 0 < R a) ∧ Integrable (fun a => R a ^ (-(1 / 2) : ℝ)) ν ∧
      (∫ a, R a ^ (-(1 / 2) : ℝ) ∂ν) ≤ c.projectedGaussianFreshHalfBound D p v := by
  intro ν R
  let A₀ := c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, 0))
  let τ := gaussianGraphCavityState A₀ U v
  have hτ := gaussianGraphCavityState_posSemidef A₀ U v
  have ht := gaussianGraphCavityState_trace_one A₀ U v hv hr.ne'
  have hR (a) : R a = c.projectedGaussianFreshProbe φ v τ a :=
    c.projectedGaussianInsertion_split_fresh φ U v hv hD r a
  simp_rw [hR]
  exact ⟨c.projectedGaussianFreshProbe_ae_pos φ hφ v τ hτ ht,
    c.projectedGaussianFreshProbe_inverse_half φ hφ v τ hτ ht⟩

private theorem measurable_projectedGaussianRows_apply (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (v : V) (s : Fin p) (i : SiteIndex G D v) :
    Measurable (fun x : gaussianGraphSamples G D p => c.projectedGaussianRows φ x v s i) := by
  have hOrd (s₀ : Fin p) :
      Measurable (fun x : gaussianGraphSamples G D p => gaussianGraphRows x v s₀ i) := by fun_prop
  by_cases hv : v ∈ c.removed
  · by_cases hs : s = 0
    · simpa only [projectedGaussianRows, projectedSiteRows_removed c _ φ ⟨v, hv⟩, ite_eq_left hs] using
        (Finset.measurable_fun_sum Finset.univ (fun a _ => measurable_const.mul (hOrd a)) :
          Measurable (fun x : gaussianGraphSamples G D p =>
            ∑ a, star (φ ⟨v, hv⟩ a) * gaussianGraphRows x v a i))
    · simp only [projectedGaussianRows, projectedSiteRows_removed c _ φ ⟨v, hv⟩, ite_eq_right hs]
      exact measurable_const
  · simpa only [projectedGaussianRows, projectedSiteRows_remaining c _ φ ⟨v, hv⟩] using hOrd s

@[fun_prop] theorem measurable_projectedGaussianPartialContraction (c : Cut G)
    (φ : c.removed → Fin p → ℂ) (U : Finset V) :
    Measurable (fun x : gaussianGraphSamples G D p => partialContraction (c.projectedGaussianRows φ x) U) := by
  have hM (v : V) (a b : SiteIndex G D v) :
      Measurable (fun x : gaussianGraphSamples G D p =>
        activityOperators (c.projectedGaussianRows φ x) U v a b) := by
    by_cases hv : v ∈ U
    · simp only [activityOperators, hv, ite_true, activeGram, Matrix.of_apply]
      exact measurable_const.mul (Finset.measurable_fun_sum _ fun s _ =>
        (c.measurable_projectedGaussianRows_apply φ v s a).mul
          (Complex.continuous_conj.measurable.comp (c.measurable_projectedGaussianRows_apply φ v s b)))
    · simp only [activityOperators, hv, ite_false]
      exact measurable_const
  unfold partialContraction doubleContraction
  exact (Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun k _ =>
    Finset.measurable_fun_sum _ fun b _ =>
      Finset.measurable_fun_prod _ fun v _ => hM v (atSite v k) (atSite v b))).div_const _

private theorem projectedGaussianPartialContraction_fresh (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (U : Finset V) {v : V} (hv : v ∉ U)
    (r : gaussianGraphOutsideSamples G D p v) (a b : gaussianGraphSiteSample G D p v) :
    partialContraction (c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, a))) U =
      partialContraction (c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, b))) U := by
  simp only [partialContraction, c.projectedGaussianActivity_fresh φ r a b U hv]

private theorem projectedGaussianPartialOutside_of_ae_pos (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (U : Finset V) (v : V) (hv : v ∉ U)
    (h : ∀ᵐ x ∂gaussianGraphLaw G D p, 0 < partialContraction (c.projectedGaussianRows φ x) U) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      0 < partialContraction (c.projectedGaussianRows φ ((gaussianGraphSplit G D p v).symm (r, 0))) U := by
  let e := gaussianGraphSplit G D p v
  let ν := gaussianGraphSiteLaw G D p v
  let μ := gaussianGraphOutsideLaw G D p v
  let F (x : gaussianGraphSamples G D p) := partialContraction (c.projectedGaussianRows φ x) U
  have hMP := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v
  have hProd : ∀ᵐ z ∂μ.prod ν, 0 < F (e.symm z) :=
    (hMP.symm e).quasiMeasurePreserving.ae (p := fun x => 0 < F x) h
  filter_upwards [Measure.ae_ae_of_ae_prod hProd] with r hr
  obtain ⟨a, ha⟩ := hr.exists
  simpa only [F, e, c.projectedGaussianPartialContraction_fresh φ U hv r a 0] using ha

/-- All partially filled contractions are positive almost surely, including
the profiles where an arbitrary fixed region uses rank-one projected rows. -/
theorem projectedGaussianPartialContraction_ae_pos (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1) (hD : D ≠ 0) :
    ∀ᵐ x ∂gaussianGraphLaw G D p, ∀ U : Finset V,
      0 < partialContraction (c.projectedGaussianRows φ x) U := by
  classical
  apply ae_all_iff.2
  intro U
  induction U using Finset.induction_on with
  | empty => exact ae_of_all _ fun x => by rw [partialContraction_empty _ hD]; exact zero_lt_one
  | insert v U hv ih =>
    let ν := gaussianGraphSiteLaw G D p v
    let μ := gaussianGraphOutsideLaw G D p v
    let e := gaussianGraphSplit G D p v
    let F (U : Finset V) (x : gaussianGraphSamples G D p) := partialContraction (c.projectedGaussianRows φ x) U
    have hMP := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v
    have hOld := c.projectedGaussianPartialOutside_of_ae_pos φ U v hv ih
    have hMeas : MeasurableSet {z | 0 < F (insert v U) (e.symm z)} :=
      measurableSet_lt measurable_const
        ((c.measurable_projectedGaussianPartialContraction φ (insert v U)).comp e.symm.measurable)
    have hProd : ∀ᵐ z ∂μ.prod ν, 0 < F (insert v U) (e.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae hMeas).2
      filter_upwards [hOld] with r hr
      filter_upwards [(c.projectedGaussianInsertion_conditional φ hφ U v hv hD r hr).1] with a ha
      have hBase : 0 < F U (e.symm (r, a)) := by
        simpa only [F, e, c.projectedGaussianPartialContraction_fresh φ U hv r a 0] using hr
      exact (div_pos_iff_of_pos_right hBase).mp ha
    filter_upwards [hMP.quasiMeasurePreserving.ae hProd] with x hx
    change 0 < F (insert v U) (e.symm (e x)) at hx
    rwa [e.symm_apply_apply] at hx

omit [NeZero p] in
theorem projectedGaussianFreshHalfBound_nonneg (c : Cut G) (D p : ℕ) (v : V) :
    0 ≤ c.projectedGaussianFreshHalfBound D p v := by
  have h (n q : ℕ) : 0 ≤ gaussianHalfBound n q := by
    apply mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
    apply integral_nonneg
    intro x
    apply Real.rpow_nonneg _ _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  unfold projectedGaussianFreshHalfBound
  split
  · exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) (h _ _)
  · exact h _ _

/-- The inverse-half power of a ratio of partial contractions on the same
projected Gaussian site profile. -/
def projectedGaussianRatioNegHalf (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (U T : Finset V) (x : gaussianGraphSamples G D p) : ℝ :=
  (partialContraction (c.projectedGaussianRows φ x) T /
    partialContraction (c.projectedGaussianRows φ x) U) ^ (-(1 / 2) : ℝ)

private theorem projectedGaussianRatioNegHalf_nonneg (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (U T : Finset V) (x : gaussianGraphSamples G D p) :
    0 ≤ c.projectedGaussianRatioNegHalf φ U T x :=
  Real.rpow_nonneg (div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _)) _

@[fun_prop] theorem measurable_projectedGaussianRatioNegHalf (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (U T : Finset V) : Measurable (c.projectedGaussianRatioNegHalf (D := D) φ U T) :=
  ((c.measurable_projectedGaussianPartialContraction φ T).div
    (c.measurable_projectedGaussianPartialContraction φ U)).pow_const _

/-- Condition one fresh vertex at a time. The inverse-half moment of the whole
fixed-cluster readout is bounded by the product of its local Gaussian bounds. -/
theorem projectedGaussianRatio_inverse_half (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1) (hD : D ≠ 0)
    (U S : Finset V) (hDis : Disjoint U S) :
    let μ₀ := gaussianGraphLaw G D p
    let f := c.projectedGaussianRatioNegHalf (D := D) φ U (U ∪ S)
    Integrable f μ₀ ∧ (∫ x, f x ∂μ₀) ≤ ∏ v ∈ S, c.projectedGaussianFreshHalfBound D p v := by
  classical
  let μ₀ := gaussianGraphLaw G D p
  have hPos (T : Finset V) :
      ∀ᵐ x ∂μ₀, 0 < partialContraction (c.projectedGaussianRows φ x) T :=
    (c.projectedGaussianPartialContraction_ae_pos φ hφ hD).mono (fun _ hx => hx T)
  induction S using Finset.induction_on with
  | empty =>
    let f := c.projectedGaussianRatioNegHalf (D := D) φ U (U ∪ ∅)
    have hEq : f =ᵐ[μ₀] fun _ => (1 : ℝ) := by
      filter_upwards [hPos U] with x hx
      simp only [f, projectedGaussianRatioNegHalf, Finset.union_empty, div_self hx.ne', Real.one_rpow]
    change Integrable f μ₀ ∧ (∫ x, f x ∂μ₀) ≤ ∏ v ∈ (∅ : Finset V), c.projectedGaussianFreshHalfBound D p v
    refine ⟨(integrable_const 1).congr hEq.symm, ?_⟩
    rw [integral_congr_ae hEq]
    simp
  | insert v S hvS ih =>
    let T := U ∪ S
    let T' := U ∪ insert v S
    let prev := c.projectedGaussianRatioNegHalf (D := D) φ U T
    let next := c.projectedGaussianRatioNegHalf (D := D) φ U T'
    let K := c.projectedGaussianFreshHalfBound D p v
    let μ := gaussianGraphOutsideLaw G D p v
    let ν := gaussianGraphSiteLaw G D p v
    let e := gaussianGraphSplit G D p v
    let prevOutside := fun r => prev (e.symm (r, 0))
    let F (W : Finset V) (x : gaussianGraphSamples G D p) := partialContraction (c.projectedGaussianRows φ x) W
    have hvU : v ∉ U := fun hv => Finset.disjoint_left.mp hDis hv (Finset.mem_insert_self _ _)
    have hvT : v ∉ T := by simp [T, hvU, hvS]
    have hT' : T' = insert v T := by dsimp [T', T]; ext x; simp
    have hDisOld : Disjoint U S := hDis.mono_right (Finset.subset_insert _ _)
    obtain ⟨hPrevInt, hPrevBound⟩ := ih hDisOld
    have hMP := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v).symm e
    have hPrevIntProd : Integrable (fun z => prev (e.symm z)) (μ.prod ν) :=
      hMP.integrable_comp_of_integrable hPrevInt
    have hPrevConst (z) : prev (e.symm z) = prevOutside z.1 := by
      rcases z with ⟨r, a⟩
      simp only [prev, prevOutside, projectedGaussianRatioNegHalf, e,
        c.projectedGaussianPartialContraction_fresh φ T hvT r a 0,
        c.projectedGaussianPartialContraction_fresh φ U hvU r a 0]
    have hPrevOutsideInt : Integrable prevOutside μ := by
      have h' : Integrable (fun z => prevOutside z.1) (μ.prod ν) := by
        simpa only [hPrevConst] using hPrevIntProd
      exact h'.of_comp_fst (IsProbabilityMeasure.ne_zero ν)
    have hPrevOutsideIntegral : (∫ r, prevOutside r ∂μ) = ∫ x, prev x ∂μ₀ := by
      rw [← hMP.integral_comp' prev, integral_prod _ hPrevIntProd]
      simp only [hPrevConst, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hOld := c.projectedGaussianPartialOutside_of_ae_pos φ T v hvT (hPos T)
    have hJoint := integral_fresh_site_bound μ ν
      ((c.measurable_projectedGaussianRatioNegHalf φ U T').comp e.symm.measurable).aestronglyMeasurable
      (fun z => c.projectedGaussianRatioNegHalf_nonneg φ U T' (e.symm z))
      (hPrevOutsideInt.mul_const K) (error := fun z => next (e.symm z))
    have hCond : ∀ᵐ r ∂μ,
        Integrable (fun a => next (e.symm (r, a))) ν ∧
          (∫ a, next (e.symm (r, a)) ∂ν) ≤ prevOutside r * K := by
      filter_upwards [hOld] with r hr
      let R := fun a => F (insert v T) (e.symm (r, a)) / F T (e.symm (r, a))
      obtain ⟨_, hRint, hRbound⟩ := c.projectedGaussianInsertion_conditional φ hφ T v hvT hD r hr
      have hEq (a) : next (e.symm (r, a)) = prevOutside r * R a ^ (-(1 / 2) : ℝ) := by
        have hF : 0 < F T (e.symm (r, a)) := by
          simpa only [F, e, c.projectedGaussianPartialContraction_fresh φ T hvT r a 0] using hr
        rw [← hPrevConst (r, a)]
        have hAlg : F T' (e.symm (r, a)) / F U (e.symm (r, a)) =
            (F T (e.symm (r, a)) / F U (e.symm (r, a))) * R a := by
          dsimp only [R]
          rw [hT', div_mul_div_comm, mul_comm (F U (e.symm (r, a))) (F T (e.symm (r, a)))]
          exact (mul_div_mul_left _ _ hF.ne').symm
        change ((F T' (e.symm (r, a)) / F U (e.symm (r, a))) ^ (-(1 / 2) : ℝ) = _)
        rw [hAlg, Real.mul_rpow (div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _))
          (div_nonneg (partialContraction_nonneg _ _) (partialContraction_nonneg _ _))]
        rfl
      simp_rw [hEq]
      refine ⟨hRint.const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hRbound (c.projectedGaussianRatioNegHalf_nonneg φ U T _)
    obtain ⟨hInt, hBound⟩ := hJoint hCond
    change Integrable next μ₀ ∧ (∫ x, next x ∂μ₀) ≤ ∏ w ∈ insert v S, c.projectedGaussianFreshHalfBound D p w
    refine ⟨(hMP.integrable_comp_emb e.symm.measurableEmbedding).mp hInt, ?_⟩
    calc
      _ = ∫ z, next (e.symm z) ∂μ.prod ν := (hMP.integral_comp' next).symm
      _ ≤ ∫ r, prevOutside r * K ∂μ := hBound
      _ = (∫ x, prev x ∂μ₀) * K := by rw [integral_mul_const, hPrevOutsideIntegral]
      _ ≤ (∏ w ∈ S, c.projectedGaussianFreshHalfBound D p w) * K :=
        mul_le_mul_of_nonneg_right hPrevBound (c.projectedGaussianFreshHalfBound_nonneg D p v)
      _ = _ := by rw [Finset.prod_insert hvS, mul_comm]

/-- Read the Gaussian region on its exterior state, with fixed-axis projections
at the sites of a specified subregion. The free interior bond labels are divided out. -/
def gaussianCutFillReadout (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (U : Finset V) (x : gaussianGraphSamples G D p) : ℝ :=
  c.normalizedCutReadout (gaussianGraphRows x) U
    (fun v => activeGram (cProj.projectedGaussianRows φ x) v.1) /
      (D : ℝ) ^ Fintype.card c.InsideEdge

set_option maxHeartbeats 800000 in
theorem gaussianCutFillReadout_ae_eq (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (hsub : cProj.removed ⊆ c.removed) (hp : 1 < p) (hD : D ≠ 0)
    (U : Finset V) (hU : Disjoint U c.removed) :
    ∀ᵐ x ∂gaussianGraphLaw G D p, c.gaussianCutFillReadout cProj φ U x =
      partialContraction (cProj.projectedGaussianRows φ x) (U ∪ c.removed) /
        partialContraction (cProj.projectedGaussianRows φ x) U := by
  filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (p := p) hD hp] with x hx
  let A := gaussianGraphRows x
  let B := cProj.projectedGaussianRows φ x
  have hOutside (v : c.Remaining) : B v.1 = A v.1 :=
    cProj.projectedSiteRows_remaining A φ ⟨v.1, fun hv => v.2 (hsub hv)⟩
  have hRead := c.normalizedCutReadout_partialFill A B U c.removed hU (Finset.Subset.refl _)
    hOutside hD (hx c U)
  have hFill : (fun v : c.removed => activityOperators B c.removed v.1) =
      fun v : c.removed => activeGram B v.1 := by
    funext v
    simp only [activityOperators, ite_eq_left v.2]
  rw [hFill] at hRead
  exact hRead

/-- The actual fixed-cluster readout is positive almost surely and has the
product inverse-half bound, for ordinary or projected rows on the region. -/
theorem gaussianCutFillReadout_inverse_half (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (hsub : cProj.removed ⊆ c.removed) (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (hp : 1 < p) (hD : D ≠ 0) (U : Finset V) (hU : Disjoint U c.removed) :
    let μ := gaussianGraphLaw G D p
    let R := c.gaussianCutFillReadout cProj φ U
    (∀ᵐ x ∂μ, 0 < R x) ∧ Integrable (fun x => R x ^ (-(1 / 2) : ℝ)) μ ∧
      (∫ x, R x ^ (-(1 / 2) : ℝ) ∂μ) ≤
        ∏ v ∈ c.removed, cProj.projectedGaussianFreshHalfBound D p v := by
  intro μ R
  have hEq := c.gaussianCutFillReadout_ae_eq cProj φ hsub hp hD U hU
  have hPos : ∀ᵐ x ∂μ, 0 < R x := by
    filter_upwards [hEq, cProj.projectedGaussianPartialContraction_ae_pos φ hφ hD] with x hx hxPos
    change 0 < c.gaussianCutFillReadout cProj φ U x
    rw [hx]
    exact div_pos (hxPos _) (hxPos _)
  obtain ⟨hint, hbound⟩ := cProj.projectedGaussianRatio_inverse_half φ hφ hD U c.removed hU
  have hf : (fun x => R x ^ (-(1 / 2) : ℝ)) =ᵐ[μ]
      cProj.projectedGaussianRatioNegHalf φ U (U ∪ c.removed) :=
    hEq.mono (fun _ hx => congrArg (fun z : ℝ => z ^ (-(1 / 2) : ℝ)) hx)
  exact ⟨hPos, hint.congr hf.symm, (integral_congr_ae hf).trans_le hbound⟩

private theorem gaussianProbeMatrix_entry_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (i j : ι) :
    Integrable (fun x => gaussianProbeMatrix (p := q) x i j) (law (Fin q × ι)) ∧
      (∫ x, gaussianProbeMatrix (p := q) x i j ∂law (Fin q × ι)) =
        (1 : Matrix ι ι ℂ) i j := by
  have hint (s : Fin q) : Integrable
      (fun x => coordinate (s, i) x * conj (coordinate (s, j) x)) (law (Fin q × ι)) :=
    (memLp_coordinate_mul_conj (s, i) (s, j)).integrable (by norm_num)
  simp_rw [gaussianProbeMatrix_apply, gaussianSiteEntry]
  refine ⟨(integrable_finsetSum _ fun s _ => hint s).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun s _ => hint s]
  simp only [integral_coordinate_mul_conj, delta, Prod.mk.injEq, true_and, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · simp [h, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne q : (q : ℂ) ≠ 0)]
  · simp [h]

/-- The conditional mean multiplier of a site's Gram. -/
def projectedGaussianSiteScale (c : Cut G) (p : ℕ) (v : V) : ℝ :=
  if v ∈ c.removed then (p : ℝ)⁻¹ else 1

private def gaussianLocalFillGram (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (v : V) (a : gaussianGraphSiteSample G D p v) : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ :=
  let e := Fintype.equivFin (SiteIndex G D v)
  if hv : v ∈ c.removed then (p : ℝ)⁻¹ •
    (gaussianProbeMatrix (gaussianCollapsePhysical (φ ⟨v, hv⟩) a)).submatrix e e
  else (gaussianProbeMatrix a).submatrix e e

private theorem gaussianLocalFillGram_eq_activeGram (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (x : gaussianGraphSamples G D p) (v : V) :
    c.gaussianLocalFillGram φ v (x v) = activeGram (c.projectedGaussianRows φ x) v := by
  let e := Fintype.equivFin (SiteIndex G D v)
  have h := c.projectedGaussianGram_reindex φ x v
  ext i j
  have hij := congrFun (congrFun h (e i)) (e j)
  by_cases hv : v ∈ c.removed
  · simpa only [gaussianLocalFillGram, dite_eq_left hv, Matrix.smul_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, e] using hij.symm
  · simpa only [gaussianLocalFillGram, dite_eq_right hv, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, e] using hij.symm

private theorem gaussianLocalFillGram_moment (c : Cut G) (φ : c.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (v : V) (i j : SiteIndex G D v) :
    let μ := gaussianGraphSiteLaw G D p v
    let f := fun a => c.gaussianLocalFillGram φ v a i j
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      (c.projectedGaussianSiteScale p v : ℂ) * (1 : Matrix (SiteIndex G D v) (SiteIndex G D v) ℂ) i j := by
  intro μ f
  let e := Fintype.equivFin (SiteIndex G D v)
  by_cases hv : v ∈ c.removed
  · let g (x : Sample (Fin 1 × ProbeIndex G D v)) := gaussianProbeMatrix x (e i) (e j)
    let k := gaussianCollapsePhysical (ι := ProbeIndex G D v) (φ ⟨v, hv⟩)
    have hMP : MeasurePreserving k μ (law (Fin 1 × ProbeIndex G D v)) :=
      gaussianCollapsePhysical_measurePreserving _ (hφ ⟨v, hv⟩)
    obtain ⟨hg, hgmean⟩ := gaussianProbeMatrix_entry_moment (q := 1) (e i) (e j)
    have hfg : f = fun a => (p : ℂ)⁻¹ * g (k a) := by
      funext a
      simp only [f, gaussianLocalFillGram, dite_eq_left hv, Matrix.smul_apply, Matrix.submatrix_apply,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, g, k, e]
    have hmean : (∫ x, g (k x) ∂μ) = ∫ y, g y ∂law (Fin 1 × ProbeIndex G D v) := by
      have hm : AEStronglyMeasurable g (μ.map k) := hMP.map_eq.symm ▸ hg.aestronglyMeasurable
      rw [← integral_map hMP.aemeasurable hm, hMP.map_eq]
    rw [hfg]
    refine ⟨(hMP.integrable_comp_of_integrable hg).const_mul _, ?_⟩
    rw [integral_const_mul, hmean, projectedGaussianSiteScale, ite_eq_left hv,
      Complex.ofReal_inv, Complex.ofReal_natCast, show (∫ y, g y ∂law (Fin 1 × ProbeIndex G D v)) = _ from hgmean]
    simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]
  · simpa only [μ, f, gaussianGraphSiteLaw, gaussianLocalFillGram, dite_eq_right hv,
      Matrix.submatrix_apply, projectedGaussianSiteScale, ite_eq_right hv, Complex.ofReal_one,
      one_mul, Matrix.one_apply, Equiv.apply_eq_iff_eq, e] using
      gaussianProbeMatrix_entry_moment (q := p) (e i) (e j)

/-- Samples and their independent law on the inside vertices of the cut. -/
abbrev gaussianCutInsideSamples (c : Cut G) (D p : ℕ) :=
  (v : c.removed) → gaussianGraphSiteSample G D p v.1

def gaussianCutInsideLaw (c : Cut G) (D p : ℕ) : Measure (c.gaussianCutInsideSamples D p) :=
  Measure.pi fun v : c.removed => gaussianGraphSiteLaw G D p v.1

instance (c : Cut G) : IsProbabilityMeasure (c.gaussianCutInsideLaw D p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun v : c.removed => gaussianGraphSiteLaw G D p v.1))

private def gaussianInteriorEffect (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (x : c.gaussianCutInsideSamples D p) : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ :=
  c.interiorEffect fun v => cProj.gaussianLocalFillGram φ v.1 (x v)

private theorem gaussianInteriorEffect_entry_moment (c cProj : Cut G)
    (φ : cProj.removed → Fin p → ℂ) (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (a b : c.BoundaryEdge → Fin D) :
    let μ := c.gaussianCutInsideLaw D p
    let f := fun x => c.gaussianInteriorEffect cProj φ x a b
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      ((∏ v : c.removed, cProj.projectedGaussianSiteScale p v.1) : ℝ) *
        (D : ℂ) ^ Fintype.card c.InsideEdge *
        (1 : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ) a b := by
  classical
  intro μ f
  let g (ket bra : c.InsideEdge → Fin D) (v : c.removed) (z : gaussianGraphSiteSample G D p v.1) :=
    cProj.gaussianLocalFillGram φ v.1 z (c.cutAtRemoved v ket a) (c.cutAtRemoved v bra b)
  have hg (ket bra : c.InsideEdge → Fin D) (v : c.removed) :=
    cProj.gaussianLocalFillGram_moment φ hφ v.1 (c.cutAtRemoved v ket a) (c.cutAtRemoved v bra b)
  have hterm (ket bra : c.InsideEdge → Fin D) :
      Integrable (fun x : c.gaussianCutInsideSamples D p => ∏ v, g ket bra v (x v)) μ :=
    Integrable.fintype_prod_dep fun v => (hg ket bra v).1
  have hsum (ket : c.InsideEdge → Fin D) :
      Integrable (fun x : c.gaussianCutInsideSamples D p => ∑ bra, ∏ v, g ket bra v (x v)) μ :=
    integrable_finsetSum _ fun bra _ => hterm ket bra
  refine ⟨integrable_finsetSum _ fun ket _ => hsum ket, ?_⟩
  have hEg (ket bra : c.InsideEdge → Fin D) :
      (∫ x : c.gaussianCutInsideSamples D p, ∏ v, g ket bra v (x v) ∂μ) =
        (∏ v : c.removed, (cProj.projectedGaussianSiteScale p v.1 : ℂ)) *
          ∏ v : c.removed, (1 : Matrix (SiteIndex G D v.1) (SiteIndex G D v.1) ℂ)
            (c.cutAtRemoved v ket a) (c.cutAtRemoved v bra b) := by
    change (∫ x : c.gaussianCutInsideSamples D p, ∏ v, g ket bra v (x v)
      ∂(Measure.pi fun v : c.removed => gaussianGraphSiteLaw G D p v.1)) = _
    rw [integral_fintype_prod_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (hg ket bra v).2
  change (∫ x : c.gaussianCutInsideSamples D p, ∑ ket, ∑ bra, ∏ v, g ket bra v (x v) ∂μ) = _
  rw [integral_finsetSum _ fun ket _ => hsum ket]
  simp_rw [integral_finsetSum _ (fun bra _ => hterm _ bra)]
  simp_rw [hEg, ← Finset.mul_sum]
  have hOne := congrFun (congrFun (c.interiorEffect_one (D := D)) a) b
  simp only [interiorEffect, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hOne
  rw [hOne, Complex.ofReal_prod, mul_assoc]

private theorem gaussianInteriorEffect_posSemidef (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (x : c.gaussianCutInsideSamples D p) : (c.gaussianInteriorEffect cProj φ x).PosSemidef := by
  let z (v : V) : gaussianGraphSiteSample G D p v :=
    if hv : v ∈ c.removed then x ⟨v, hv⟩ else 0
  have h (v : c.removed) : cProj.gaussianLocalFillGram φ v.1 (x v) =
      activeGram (cProj.projectedGaussianRows φ z) v.1 := by
    simpa only [z, dite_eq_left v.2] using cProj.gaussianLocalFillGram_eq_activeGram φ z v.1
  simp only [gaussianInteriorEffect, h]
  exact c.interiorEffect_activeGram_posSemidef _

/-- The free-label-normalized readout of interior tensors on a boundary matrix. -/
def gaussianInteriorReadout (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (T : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ)
    (x : c.gaussianCutInsideSamples D p) : ℝ :=
  (T * c.gaussianInteriorEffect cProj φ x).trace.re / (D : ℝ) ^ Fintype.card c.InsideEdge

/-- Conditional on a fixed boundary input, the mean readout is its trace
times the product of the site covariance scales. -/
theorem gaussianInteriorReadout_mean (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1) (hD : D ≠ 0)
    (T : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ) :
    let μ := c.gaussianCutInsideLaw D p
    let f := c.gaussianInteriorReadout cProj φ T
    Integrable f μ ∧ (∫ x, f x ∂μ) =
      (∏ v : c.removed, cProj.projectedGaussianSiteScale p v.1) * T.trace.re := by
  classical
  intro μ f
  let E := c.gaussianInteriorEffect cProj φ (D := D)
  let K : ℝ := ∏ v : c.removed, cProj.projectedGaussianSiteScale p v.1
  let d : ℝ := (D : ℝ) ^ Fintype.card c.InsideEdge
  let n (x : c.gaussianCutInsideSamples D p) := (T * E x).trace
  have hEntry (i j : c.BoundaryEdge → Fin D) := c.gaussianInteriorEffect_entry_moment cProj φ hφ i j
  have ht (i j : c.BoundaryEdge → Fin D) : Integrable (fun x => T i j * E x j i) μ :=
    ((hEntry j i).1).const_mul _
  have hs (i : c.BoundaryEdge → Fin D) : Integrable (fun x => ∑ j, T i j * E x j i) μ :=
    integrable_finsetSum _ fun j _ => ht i j
  have hn : Integrable n μ := by
    simpa only [n, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using
      integrable_finsetSum Finset.univ (fun i _ => hs i)
  have hMean : (∫ x, n x ∂μ) = (K : ℂ) * (d : ℂ) * T.trace := by
    simp only [n, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ (fun i _ => hs i)]
    simp_rw [integral_finsetSum _ (fun j _ => ht _ j), integral_const_mul]
    calc
      _ = ∑ i, ∑ j, T i j * ((K : ℂ) * (d : ℂ) *
          (1 : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ) j i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simpa only [E, μ, K, d, Complex.ofReal_pow, Complex.ofReal_natCast] using (hEntry j i).2
      _ = _ := by
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  change Integrable (fun x => (n x).re / d) μ ∧
    (∫ x, (n x).re / d ∂μ) = K * T.trace.re
  refine ⟨(Complex.reCLM.integrable_comp hn).div_const d, ?_⟩
  rw [integral_div, ← RCLike.re_eq_complex_re, integral_re hn, hMean, RCLike.re_eq_complex_re,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_comm K d, mul_assoc]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast hD))

omit [Fintype V] [DecidableRel G.Adj] [NeZero p] in
private theorem projectedGaussianSiteScale_unitInterval (c : Cut G) (hp : 0 < p) (v : V) :
    0 ≤ c.projectedGaussianSiteScale p v ∧ c.projectedGaussianSiteScale p v ≤ 1 := by
  unfold projectedGaussianSiteScale
  split
  · exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _),
      inv_le_one_of_one_le₀ (by exact_mod_cast hp)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- For two fixed Hermitian boundary inputs, the conditional mean absolute
difference of their normalized readouts is at most their trace distance. -/
theorem gaussianInteriorReadout_mean_abs_sub (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1) (hD : D ≠ 0)
    (T T' : Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ)
    (hT : T.IsHermitian) (hT' : T'.IsHermitian) :
    let μ := c.gaussianCutInsideLaw D p
    let f := fun x => |c.gaussianInteriorReadout cProj φ T x -
      c.gaussianInteriorReadout cProj φ T' x|
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ Matrix.rectangularTraceNorm (T - T') := by
  intro μ f
  let H := CFC.abs (T - T')
  obtain ⟨hInt, hMean⟩ := c.gaussianInteriorReadout_mean cProj φ hφ hD H
  have hd : 0 ≤ (D : ℝ) ^ Fintype.card c.InsideEdge := pow_nonneg (Nat.cast_nonneg _) _
  have hDom (x : c.gaussianCutInsideSamples D p) : f x ≤ c.gaussianInteriorReadout cProj φ H x := by
    unfold f gaussianInteriorReadout
    rw [← sub_div, ← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul, abs_div, abs_of_nonneg hd]
    exact div_le_div_of_nonneg_right (abs_re_trace_mul_le_trace_abs_mul (hT.sub hT')
      (c.gaussianInteriorEffect_posSemidef cProj φ x)) hd
  have hMeas : AEStronglyMeasurable f μ := by
    have hi := (c.gaussianInteriorReadout_mean cProj φ hφ hD T).1
    have hi' := (c.gaussianInteriorReadout_mean cProj φ hφ hD T').1
    exact (hi.sub hi').abs.aestronglyMeasurable
  have hF : Integrable f μ := hInt.mono' hMeas (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hDom x)
  have hScale : (∏ v : c.removed, cProj.projectedGaussianSiteScale p v.1) ≤ 1 := by
    exact Finset.prod_le_one₀
      (fun v _ => (cProj.projectedGaussianSiteScale_unitInterval (NeZero.pos p) v.1).1)
      (fun v _ => (cProj.projectedGaussianSiteScale_unitInterval (NeZero.pos p) v.1).2)
  refine ⟨hF, (integral_mono hF hInt hDom).trans ?_⟩
  rw [hMean, show H.trace.re = Matrix.rectangularTraceNorm (T - T') from
    (Matrix.rectangularTraceNorm_eq_re_trace_abs _).symm]
  exact mul_le_of_le_one_left (Matrix.rectangularTraceNorm_nonneg _) hScale

/-- Original Gaussian samples on the exterior vertices. -/
abbrev gaussianCutOutsideSamples (c : Cut G) (D p : ℕ) :=
  (v : c.Remaining) → gaussianGraphSiteSample G D p v.1

def gaussianCutOutsideLaw (c : Cut G) (D p : ℕ) : Measure (c.gaussianCutOutsideSamples D p) :=
  Measure.pi fun v : c.Remaining => gaussianGraphSiteLaw G D p v.1

instance (c : Cut G) : IsProbabilityMeasure (c.gaussianCutOutsideLaw D p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun v : c.Remaining => gaussianGraphSiteLaw G D p v.1))

def gaussianCutSplit (c : Cut G) (D p : ℕ) :
    gaussianGraphSamples G D p ≃ᵐ c.gaussianCutOutsideSamples D p × c.gaussianCutInsideSamples D p :=
  (MeasurableEquiv.piEquivPiSubtypeProd (gaussianGraphSiteSample G D p)
    (fun v => v ∈ c.removed)).trans MeasurableEquiv.prodComm

omit [NeZero p] in
theorem gaussianCutSplit_measurePreserving (c : Cut G) (D p : ℕ) :
    MeasurePreserving (c.gaussianCutSplit D p) (gaussianGraphLaw G D p)
      ((c.gaussianCutOutsideLaw D p).prod (c.gaussianCutInsideLaw D p)) := by
  have h := Measure.measurePreserving_swap.comp (measurePreserving_piEquivPiSubtypeProd
    (gaussianGraphSiteLaw G D p) (fun v => v ∈ c.removed))
  convert h using 1
  · rfl
  · rfl
  · unfold gaussianCutOutsideLaw gaussianCutInsideLaw
    congr 2
    apply Subsingleton.elim

omit [NeZero p] in
private theorem gaussianCutSplit_symm_inside (c : Cut G)
    (r : c.gaussianCutOutsideSamples D p) (a : c.gaussianCutInsideSamples D p)
    (v : c.removed) : (c.gaussianCutSplit D p).symm (r, a) v.1 = a v := by
  exact congrArg (fun z : c.gaussianCutOutsideSamples D p × c.gaussianCutInsideSamples D p => z.2 v)
    ((c.gaussianCutSplit D p).apply_symm_apply (r, a))

omit [NeZero p] in
private theorem gaussianCutSplit_symm_outside (c : Cut G)
    (r : c.gaussianCutOutsideSamples D p) (a : c.gaussianCutInsideSamples D p)
    (v : c.Remaining) : (c.gaussianCutSplit D p).symm (r, a) v.1 = r v := by
  exact congrArg (fun z : c.gaussianCutOutsideSamples D p × c.gaussianCutInsideSamples D p => z.1 v)
    ((c.gaussianCutSplit D p).apply_symm_apply (r, a))

/-- The normalized exterior state depends only on exterior samples. -/
def gaussianCutOutsideState (c : Cut G) (U : Finset V) (r : c.gaussianCutOutsideSamples D p) :
    Matrix (c.BoundaryEdge → Fin D) (c.BoundaryEdge → Fin D) ℂ :=
  c.cutState (gaussianGraphRows ((c.gaussianCutSplit D p).symm (r, 0))) U

omit [NeZero p] in
theorem gaussianCutState_split (c : Cut G) (U : Finset V)
    (r : c.gaussianCutOutsideSamples D p) (a : c.gaussianCutInsideSamples D p) :
    c.cutState (gaussianGraphRows ((c.gaussianCutSplit D p).symm (r, a))) U =
      c.gaussianCutOutsideState U r := by
  unfold gaussianCutOutsideState cutState cutGram
  have h := c.cutAmplitude_congr
    (A := gaussianGraphRows ((c.gaussianCutSplit D p).symm (r, a)))
    (B := gaussianGraphRows ((c.gaussianCutSplit D p).symm (r, 0)))
    (U := U) (U' := U)
    (fun v => by
      funext s i
      simp only [gaussianGraphRows, c.gaussianCutSplit_symm_outside])
    (fun _ => Iff.rfl)
  rw [h]

theorem gaussianCutFillReadout_split (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (U : Finset V) (r : c.gaussianCutOutsideSamples D p) (a : c.gaussianCutInsideSamples D p) :
    c.gaussianCutFillReadout cProj φ U ((c.gaussianCutSplit D p).symm (r, a)) =
      c.gaussianInteriorReadout cProj φ (c.gaussianCutOutsideState U r) a := by
  let x := (c.gaussianCutSplit D p).symm (r, a)
  have h (v : c.removed) : cProj.gaussianLocalFillGram φ v.1 (a v) =
      activeGram (cProj.projectedGaussianRows φ x) v.1 := by
    simpa only [x, c.gaussianCutSplit_symm_inside] using cProj.gaussianLocalFillGram_eq_activeGram φ x v.1
  simp only [gaussianCutFillReadout, normalizedCutReadout, gaussianInteriorReadout,
    c.gaussianCutState_split U r a, gaussianInteriorEffect, h, x]

/-- Trace distance between the original and truncated exterior states. -/
def gaussianCutStateDistance (c : Cut G) (U U' : Finset V) (x : gaussianGraphSamples G D p) : ℝ :=
  Matrix.rectangularTraceNorm (c.cutState (gaussianGraphRows x) U - c.cutState (gaussianGraphRows x) U')

omit [NeZero p] in
theorem integrable_gaussianCutStateDistance (c : Cut G) (U U' : Finset V) :
    Integrable (c.gaussianCutStateDistance (D := D) (p := p) U U') (gaussianGraphLaw G D p) := by
  let B := c.BoundaryEdge → Fin D
  have hMeas : Measurable (Matrix.rectangularTraceNorm : Matrix B B ℂ → ℝ) := by
    apply measurable_of_Iic
    intro r
    exact (Matrix.isClosed_setOf_rectangularTraceNorm_le r).measurableSet
  have hNorm (A : SiteRows G D p) (W : Finset V) : Matrix.rectangularTraceNorm (c.cutState A W) ≤ 1 := by
    rw [Matrix.rectangularTraceNorm_eq_re_trace_abs,
      CFC.abs_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr (c.cutState_posSemidef A W))]
    by_cases h : (c.cutGram A W).trace ≠ 0
    · rw [c.cutState_trace A W h, Complex.one_re]
    · rw [cutState, not_not.mp h, inv_zero, zero_smul, Matrix.trace_zero, Complex.zero_re]
      exact zero_le_one
  have hNeg (A : Matrix B B ℂ) : Matrix.rectangularTraceNorm (-A) = Matrix.rectangularTraceNorm A := by
    rw [← neg_one_smul ℂ A, Matrix.rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]
  let hA := c.measurable_gaussianCutState (D := D) (p := p) U
  let hA' := c.measurable_gaussianCutState (D := D) (p := p) U'
  have hSub : Measurable (fun x : gaussianGraphSamples G D p =>
      c.cutState (gaussianGraphRows x) U - c.cutState (gaussianGraphRows x) U') := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [Matrix.sub_apply]
    exact (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hA).sub
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hA')
  refine (integrable_const (2 : ℝ)).mono' (hMeas.comp hSub).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [gaussianCutStateDistance, Real.norm_of_nonneg (Matrix.rectangularTraceNorm_nonneg _), sub_eq_add_neg]
  refine (Matrix.rectangularTraceNorm_add_le _ _).trans ?_
  rw [hNeg, show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add (hNorm (gaussianGraphRows x) U) (hNorm (gaussianGraphRows x) U')

/-- The same fixed interior tensors can be filled into the original and
truncated Gaussian exterior states. The mean absolute readout error is at
most the mean trace distance of those exterior states. -/
theorem gaussianCutFillReadout_mean_abs_sub (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (hsub : cProj.removed ⊆ c.removed) (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (hp : 1 < p) (hD : D ≠ 0) (U U' : Finset V) (hU : Disjoint U c.removed)
    (hU' : Disjoint U' c.removed) :
    let μ₀ := gaussianGraphLaw G D p
    let f := fun x => |c.gaussianCutFillReadout cProj φ U x - c.gaussianCutFillReadout cProj φ U' x|
    Integrable f μ₀ ∧ (∫ x, f x ∂μ₀) ≤ ∫ x, c.gaussianCutStateDistance U U' x ∂μ₀ := by
  intro μ₀ f
  let μ := c.gaussianCutOutsideLaw D p
  let ν := c.gaussianCutInsideLaw D p
  let e := c.gaussianCutSplit D p
  let T (r : c.gaussianCutOutsideSamples D p) := c.gaussianCutOutsideState U r
  let T' (r : c.gaussianCutOutsideSamples D p) := c.gaussianCutOutsideState U' r
  let dist r := Matrix.rectangularTraceNorm (T r - T' r)
  have hMP := (c.gaussianCutSplit_measurePreserving D p).symm e
  have hDistProd : Integrable (fun z => c.gaussianCutStateDistance U U' (e.symm z)) (μ.prod ν) :=
    hMP.integrable_comp_of_integrable (c.integrable_gaussianCutStateDistance U U')
  have hDistEq (z) : c.gaussianCutStateDistance U U' (e.symm z) = dist z.1 := by
    rcases z with ⟨r, a⟩
    simp only [gaussianCutStateDistance, e, c.gaussianCutState_split U r a,
      c.gaussianCutState_split U' r a, dist, T, T']
  have hDistOut : Integrable dist μ := by
    have h : Integrable (fun z => dist z.1) (μ.prod ν) := by simpa only [hDistEq] using hDistProd
    exact h.of_comp_fst (IsProbabilityMeasure.ne_zero ν)
  have hDistMean : (∫ r, dist r ∂μ) = ∫ x, c.gaussianCutStateDistance U U' x ∂μ₀ := by
    rw [← hMP.integral_comp', integral_prod _ hDistProd]
    simp only [hDistEq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hMeas (W : Finset V) (hW : Disjoint W c.removed) :
      AEMeasurable (c.gaussianCutFillReadout (D := D) cProj φ W) μ₀ := by
    have h := (cProj.measurable_projectedGaussianPartialContraction (D := D) φ (W ∪ c.removed)).div
      (cProj.measurable_projectedGaussianPartialContraction (D := D) φ W)
    have heq : c.gaussianCutFillReadout (D := D) cProj φ W =ᵐ[μ₀]
        fun x => partialContraction (cProj.projectedGaussianRows φ x) (W ∪ c.removed) /
          partialContraction (cProj.projectedGaussianRows φ x) W :=
      c.gaussianCutFillReadout_ae_eq cProj φ hsub hp hD W hW
    exact h.aemeasurable.congr heq.symm
  have hFmeas : AEStronglyMeasurable f μ₀ :=
    (continuous_abs.measurable.comp_aemeasurable ((hMeas U hU).sub (hMeas U' hU'))).aestronglyMeasurable
  have hCond : ∀ᵐ r ∂μ,
      Integrable (fun a => f (e.symm (r, a))) ν ∧ (∫ a, f (e.symm (r, a)) ∂ν) ≤ dist r := by
    apply ae_of_all
    intro r
    have hT : (T r).IsHermitian := (c.cutState_posSemidef _ U).isHermitian
    have hT' : (T' r).IsHermitian := (c.cutState_posSemidef _ U').isHermitian
    simpa only [f, e, c.gaussianCutFillReadout_split cProj φ U r,
      c.gaussianCutFillReadout_split cProj φ U' r, dist, T, T'] using
      c.gaussianInteriorReadout_mean_abs_sub cProj φ hφ hD (T r) (T' r) hT hT'
  obtain ⟨hInt, hBound⟩ := integral_fresh_site_bound μ ν
    (hFmeas.comp_quasiMeasurePreserving hMP.quasiMeasurePreserving) (fun z => abs_nonneg _)
    hDistOut hCond
  refine ⟨(hMP.integrable_comp_emb e.symm.measurableEmbedding).mp hInt, ?_⟩
  rw [← hMP.integral_comp' f, ← hDistMean]
  exact hBound

/-- The actual readout is a measurable function of the original Gaussian arrays. -/
@[fun_prop] theorem measurable_gaussianCutFillReadout (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (U : Finset V) : Measurable (c.gaussianCutFillReadout (D := D) cProj φ U) := by
  have hGram (v : V) (i j : SiteIndex G D v) :
      Measurable (fun x : gaussianGraphSamples G D p =>
        activeGram (cProj.projectedGaussianRows φ x) v i j) := by
    simp only [activeGram, Matrix.of_apply]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun s _ =>
      (cProj.measurable_projectedGaussianRows_apply φ v s i).mul
        (Complex.continuous_conj.measurable.comp (cProj.measurable_projectedGaussianRows_apply φ v s j)))
  have hEffect (i j : c.BoundaryEdge → Fin D) :
      Measurable (fun x : gaussianGraphSamples G D p =>
        c.interiorEffect (fun v => activeGram (cProj.projectedGaussianRows φ x) v.1) i j) := by
    simp only [interiorEffect, Matrix.of_apply]
    exact Finset.measurable_fun_sum _ fun ket _ => Finset.measurable_fun_sum _ fun bra _ =>
      Finset.measurable_fun_prod _ fun v _ =>
        hGram v.1 (c.cutAtRemoved v ket i) (c.cutAtRemoved v bra j)
  have hExterior (i j : c.BoundaryEdge → Fin D) :
      Measurable (fun x : gaussianGraphSamples G D p => c.cutState (gaussianGraphRows x) U i j) :=
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (c.measurable_gaussianCutState U)
  unfold gaussianCutFillReadout normalizedCutReadout
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact (Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => (hExterior i j).mul (hEffect j i))).div_const _

end FrontierFive.Cut

end

end PEPSProofs
