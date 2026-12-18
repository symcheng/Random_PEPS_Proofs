import PEPSProofs.ProjectedFillLaw
import PEPSProofs.ProjectedLogReadout
import PEPSProofs.FrontierExteriorFull

/-! Translate exterior-state trace errors into logarithmic readout errors for
prescribed product projections on a fixed support. -/

open MeasureTheory

namespace PEPSProofs.FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}
variable [NeZero p]

theorem gaussianCutFillReadout_log_bound (c cProj : Cut G) (φ : cProj.removed → Fin p → ℂ)
    (hsub : cProj.removed ⊆ c.removed) (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (hp : 1 < p) (hD : D ≠ 0) (U U' : Finset V) (hU : Disjoint U c.removed)
    (hU' : Disjoint U' c.removed) :
    let μ := gaussianGraphLaw G D p
    let a := c.gaussianCutFillReadout cProj φ U
    let b := c.gaussianCutFillReadout cProj φ U'
    let H := ∏ v ∈ c.removed, cProj.projectedGaussianFreshHalfBound D p v
    let err := fun x ↦ |Real.log (a x) - Real.log (b x)|
    Integrable err μ ∧ (∫ x, err x ∂μ) ≤ 8 * (1 + H) ^ (3 / 4 : ℝ) *
      (∫ x, c.gaussianCutStateDistance U U' x ∂μ) ^ (1 / 4 : ℝ) := by
  intro μ a b H err
  have hma : Measurable a := c.measurable_gaussianCutFillReadout cProj φ U
  have hmb : Measurable b := c.measurable_gaussianCutFillReadout cProj φ U'
  obtain ⟨hpa, hia, hA⟩ := c.gaussianCutFillReadout_inverse_half cProj φ hsub hφ hp hD U hU
  obtain ⟨hpb, hib, hB⟩ := c.gaussianCutFillReadout_inverse_half cProj φ hsub hφ hp hD U' hU'
  obtain ⟨hint, hdist⟩ := c.gaussianCutFillReadout_mean_abs_sub cProj φ hsub hφ hp hD U U' hU hU'
  obtain ⟨hlog, hle⟩ := integral_abs_log_sub_of_inverse_half hma hmb hpa hpb hint hia hib
  refine ⟨hlog, hle.trans ?_⟩
  have h₃ (f : gaussianGraphSamples G D p → ℝ) (hm : Measurable f)
      (hp : ∀ᵐ x ∂μ, 0 < f x) (hi : Integrable (fun x ↦ f x ^ (-(1 / 2) : ℝ)) μ)
      (hb : (∫ x, f x ^ (-(1 / 2) : ℝ) ∂μ) ≤ H) :
      (∫ x, f x ^ (-(1 / 3) : ℝ) ∂μ) ^ (3 / 4 : ℝ) ≤ (1 + H) ^ (3 / 4 : ℝ) := by
    apply Real.rpow_le_rpow (integral_nonneg_of_ae (hp.mono fun _ h ↦ Real.rpow_nonneg h.le _))
    · exact (integral_inverse_third_le_one_add_half hm hp hi).trans (add_le_add_right hb 1)
    · norm_num
  have hdist' := Real.rpow_le_rpow (integral_nonneg (fun _ ↦ abs_nonneg _)) hdist
    (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have ha₀ : 0 ≤ (∫ x, a x ^ (-(1 / 3) : ℝ) ∂μ) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg_of_ae (hpa.mono fun _ h ↦ Real.rpow_nonneg h.le _)) _
  have hb₀ : 0 ≤ (∫ x, b x ^ (-(1 / 3) : ℝ) ∂μ) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg_of_ae (hpb.mono fun _ h ↦ Real.rpow_nonneg h.le _)) _
  calc
    _ ≤ 4 * (∫ x, c.gaussianCutStateDistance U U' x ∂μ) ^ (1 / 4 : ℝ) *
        ((1 + H) ^ (3 / 4 : ℝ) + (1 + H) ^ (3 / 4 : ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdist' (by norm_num))
        (add_le_add (h₃ a hma hpa hia hA) (h₃ b hmb hpb hib hB))
        (add_nonneg ha₀ hb₀)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (integral_nonneg fun _ ↦ Matrix.rectangularTraceNorm_nonneg _) _))
    _ = _ := by ring

theorem gaussianCutFillReadout_restore_log (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (X : Finset V) {m n : ℕ} (hm : X.card ≤ m) (order : Fin n ≃ (exteriorCut G X).selected)
    (cProj : Cut G) (φ : cProj.removed → Fin p → ℂ) (hsub : cProj.removed ⊆ X)
    (hφ : ∀ w, ∑ s, Complex.normSq (φ w s) = 1)
    (U W : Finset V) (hU : Disjoint U X) (hW : Disjoint W X)
    (t : ℕ) (hfar : ∀ w ∈ W, ∀ x ∈ X, t + 1 ≤ G.dist w x)
    (hlocal : ∀ (S : Finset V) (w : V), w ∈ W → w ∉ S →
      Cut.LocalSectorBounds w (fun d : Cut G ↦ d.observedErrorMean (p := p) S (insert w S))) :
    let c := exteriorCut G X
    let μ := gaussianGraphLaw G 5 p
    let H := ∏ v ∈ X, cProj.projectedGaussianFreshHalfBound 5 p v
    let err := fun x ↦ |Real.log (c.gaussianCutFillReadout cProj φ (U ∪ W) x) -
      Real.log (c.gaussianCutFillReadout cProj φ U x)|
    Integrable err μ ∧ (∫ x, err x ∂μ) ≤ 8 * (1 + H) ^ (3 / 4 : ℝ) *
      ((W.card : ℝ) * (2 * (6 : ℝ) ^ (2 * m) * Real.exp (-(t : ℝ) / 100))) ^ (1 / 4 : ℝ) := by
  intro c μ H err
  have hUW : Disjoint (U ∪ W) c.removed := Finset.disjoint_union_left.mpr ⟨hU, hW⟩
  obtain ⟨hint, hmean⟩ := c.gaussianCutFillReadout_log_bound cProj φ hsub hφ hp (by decide : 5 ≠ 0)
    (U ∪ W) U hUW hU
  have heq (x : gaussianGraphSamples G 5 p) : c.gaussianCutStateDistance (U ∪ W) U x =
      c.exteriorDistance order U (U ∪ W) x := (exteriorDistance_eq_full X order U (U ∪ W) x).symm
  have hdist := exteriorDistance_restore hp hdegree X hm order U W t hfar hlocal
  have hnonneg : 0 ≤ ∫ x, c.exteriorDistance order U (U ∪ W) x ∂μ :=
    integral_nonneg (fun _ ↦ Matrix.traceNorm_nonneg _)
  have hH : 0 ≤ H := Finset.prod_nonneg (fun v _ ↦ cProj.projectedGaussianFreshHalfBound_nonneg 5 p v)
  refine ⟨hint, hmean.trans ?_⟩
  simp_rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg hdist (by norm_num))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (show 0 ≤ 1 + H from add_nonneg zero_le_one hH) _))

end PEPSProofs.FrontierFive.Cut
