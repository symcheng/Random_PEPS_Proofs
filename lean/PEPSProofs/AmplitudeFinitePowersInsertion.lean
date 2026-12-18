import PEPSProofs.AmplitudeFinitePowersDomains
import PEPSProofs.AmplitudeFinitePowersEuler
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Logarithm of the actual insertion ratio under the original Gaussian graph law. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {U : Finset V} {v : V}

def logInsertion (U : Finset V) (v : V) (x : gaussianGraphSamples G D 1) : ℝ :=
  Real.log (partialContraction (gaussianGraphRows x) (insert v U) /
    partialContraction (gaussianGraphRows x) U)

def outsideCavity (U : Finset V) (v : V) (r : gaussianGraphOutsideSamples G D 1 v) :=
  gaussianGraphCavityState (gaussianGraphRows ((gaussianGraphSplit G D 1 v).symm (r, 0))) U v

theorem outside_state (hD : D ≠ 0) (v : V) (U : Finset V) :
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 1 v, (outsideCavity U v r).trace = 1 ∧
      ((∀ u : V, u ≠ v → u ∈ U) → outsideCavity U v r * outsideCavity U v r = outsideCavity U v r) := by
  let e := gaussianGraphSplit G D 1 v
  let c := FrontierFive.exteriorCut G {v}
  have h := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have ha := h.quasiMeasurePreserving.ae (gaussian_cut_nonzero (G := G) hD)
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with r hr
  obtain ⟨x, hx⟩ := hr.exists
  unfold outsideCavity
  rw [← gaussianGraphCavityState_split_fresh U v r x, cavity_numbering, Matrix.trace_submatrix_equiv]
  refine ⟨c.cutState_trace _ _ (hx c U), fun hu ↦ ?_⟩
  rw [Matrix.submatrix_mul_equiv, full_cut_projection c _ (fun u ↦
    hu u.val (fun he ↦ u.property (Finset.mem_singleton.mpr he))) (hx c U)]

theorem outside_purity (hD : D ≠ 0) (v : V) (U : Finset V) :
    let μ := gaussianGraphOutsideLaw G D 1 v
    let P := fun r : gaussianGraphOutsideSamples G D 1 v ↦ purity (outsideCavity U v r)
    Integrable P μ ∧ Integrable (fun r ↦ P r ^ (1 / 8 : ℝ)) μ ∧
      (∫ r, P r ^ (1 / 8 : ℝ) ∂μ) ≤ (∫ r, P r ∂μ) ^ (1 / 8 : ℝ) := by
  intro μ P
  have hm : Measurable P := by
    have hm' : Measurable (outsideCavity (G := G) (D := D) U v) :=
      (measurable_gaussianGraphCavityState U v).comp
        ((gaussianGraphSplit G D 1 v).symm.measurable.comp (measurable_id'.prodMk measurable_const))
    simp only [P, purity, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Complex.continuous_re.measurable.comp
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm')).mul
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hm'))
  have hr : ∀ᵐ r ∂μ, 0 ≤ P r ∧ P r ≤ 1 := (outside_state (G := G) hD v U).mono
    fun r hx ↦ purity_range (gaussianGraphCavityState_posSemidef _ _ _) hx.1
  have hi : Integrable P μ := (integrable_const 1).mono' hm.aestronglyMeasurable
    (hr.mono fun _ hx ↦ (Real.norm_of_nonneg hx.1).le.trans hx.2)
  have hs : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have hp : Integrable (fun r ↦ P r ^ (1 / 8 : ℝ)) μ :=
    (integrable_const 1).mono' (hm.pow_const _).aestronglyMeasurable
      (hr.mono fun _ hx ↦ (Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)).le.trans
        (Real.rpow_le_one hx.1 hx.2 hs))
  exact ⟨hi, hp, (Real.concaveOn_rpow hs (by norm_num)).le_map_integral
    (Real.continuous_rpow_const hs).continuousOn isClosed_Ici (hr.mono fun _ hx ↦ hx.1) hi hp⟩

theorem mean_outside (v : V) (U : Finset V) :
    (∫ r, purity (outsideCavity U v r) ∂gaussianGraphOutsideLaw G D 1 v) =
      ∫ x, purity (gaussianGraphCavityState (gaussianGraphRows x) U v) ∂gaussianGraphLaw G D 1 := by
  let e := gaussianGraphSplit G D 1 v
  have h := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  rw [← h.integral_comp' (fun x ↦ purity (gaussianGraphCavityState (gaussianGraphRows x) U v))]
  change _ = ∫ z, purity (gaussianGraphCavityState (gaussianGraphRows (e.symm z)) U v) ∂_
  simp_rw [show ∀ z, gaussianGraphCavityState (gaussianGraphRows (e.symm z)) U v =
    outsideCavity U v z.1 from fun z ↦ gaussianGraphCavityState_split_fresh U v z.1 z.2]
  rw [integral_fun_fst (fun r ↦ purity (outsideCavity U v r)), probReal_univ, one_smul]

theorem insertion_split (hD : D ≠ 0) (hv : v ∉ U) (r : gaussianGraphOutsideSamples G D 1 v)
    (a : gaussianGraphSiteSample G D 1 v) :
    logInsertion U v ((gaussianGraphSplit G D 1 v).symm (r, a)) =
      Real.log (gaussianProbeTrace (outsideCavity U v r) a) := by
  exact congrArg Real.log (gaussianGraph_readout_split_fresh U v hv hD r a)

theorem log_insertion_bound (hD : D ≠ 0) (hv : v ∉ U) :
    Integrable (logInsertion U v) (gaussianGraphLaw G D 1) ∧
      (∫ x, |logInsertion U v x| ∂gaussianGraphLaw G D 1) ≤ logFactor *
        (∫ x, purity (gaussianGraphCavityState (gaussianGraphRows x) U v)
          ∂gaussianGraphLaw G D 1) ^ (1 / 8 : ℝ) := by
  let μ := gaussianGraphOutsideLaw G D 1 v
  let ν := gaussianGraphSiteLaw G D 1 v
  let e := gaussianGraphSplit G D 1 v
  let f := logInsertion (G := G) (D := D) U v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have hm : Measurable f := Real.measurable_log.comp
    ((measurable_gaussianGraph_partialContraction (insert v U)).div
      (measurable_gaussianGraph_partialContraction U))
  obtain ⟨_, hi, hj⟩ := outside_purity (G := G) hD v U
  have hl := integral_fresh_site_bound μ ν (error := fun z ↦ |f (e.symm z)|)
    (hemeas := ((continuous_abs.measurable.comp hm).comp e.symm.measurable).aestronglyMeasurable)
    (fun _ ↦ abs_nonneg _) (hi.const_mul logFactor) (by
      filter_upwards [outside_state (G := G) hD v U] with r hr
      simp only [f, e, insertion_split hD hv]
      obtain ⟨hi', hb⟩ := probe_log_bound (gaussianGraphCavityState_posSemidef _ _ _) hr.1
      exact ⟨hi'.abs, hb⟩)
  constructor
  · apply (integrable_norm_iff hm.aestronglyMeasurable).mp
    exact (hs.integrable_comp_emb e.symm.measurableEmbedding).mp hl.1
  rw [← mean_outside, ← hs.integral_comp' (fun x ↦ |logInsertion U v x|)]
  refine hl.2.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hj logFactor_pos.le

theorem log_insertion_full (hD : D ≠ 0) (hv : v ∉ U) (hu : ∀ u : V, u ≠ v → u ∈ U) :
    (∫ x, logInsertion U v x ∂gaussianGraphLaw G D 1) = -Real.eulerMascheroniConstant := by
  let e := gaussianGraphSplit G D 1 v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have hi := (hs.integrable_comp_emb e.symm.measurableEmbedding).mpr
    (log_insertion_bound (G := G) hD hv).1
  rw [← hs.integral_comp' (logInsertion U v), integral_prod (fun z ↦ logInsertion U v (e.symm z)) hi]
  refine (integral_congr_ae (g := fun _ ↦ -Real.eulerMascheroniConstant) ?_).trans (by simp)
  filter_upwards [outside_state (G := G) hD v U] with r hr
  simp only [e, insertion_split hD hv]
  exact pure_log (gaussianGraphCavityState_posSemidef _ _ _) hr.1 (hr.2 hu)

end PEPSProofs.AmplitudeFinitePowers
