import PEPSProofs.TorusPrefixEstimator
import PEPSProofs.GraphGaussian
import PEPSProofs.FrontierReadout

/-! The probability part of `thm:A` for the original independent Gaussian
torus law. The accuracy assumption is the mean trace distance of the actual
row-major prefix cavities in `def:apl`. -/

open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped Matrix ComplexOrder

namespace PEPSProofs

section GraphComparison

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D p : ℕ}

/-- The distance between two normalized cavities, in the numbered basis of the probe. -/
noncomputable def gaussianCavityDistance (U U' : Finset V) (v : V)
    (x : gaussianGraphSamples G D p) : ℝ :=
  Matrix.traceNorm (gaussianGraphCavityState (gaussianGraphRows x) U' v -
    gaussianGraphCavityState (gaussianGraphRows x) U v)

private theorem traceNorm_eq_one_of_density {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (htrace : M.trace = 1) : Matrix.traceNorm M = 1 := by
  rw [traceNorm_eq_sum_abs_eigenvalues hM.isHermitian]
  simp_rw [fun i ↦ abs_of_nonneg (hM.eigenvalues_nonneg i)]
  have h := congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
  simpa [htrace, Complex.re_sum] using h.symm

private theorem traceNorm_sub_le_two {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hm : M.trace = 1) (hn : N.trace = 1) :
    Matrix.traceNorm (N - M) ≤ 2 := by
  rw [sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le N (-M)).trans ?_
  rw [← neg_one_smul ℂ M, Matrix.traceNorm_smul, traceNorm_eq_one_of_density hM hm,
    traceNorm_eq_one_of_density hN hn]
  norm_num

theorem measurable_gaussianCavityDistance (U U' : Finset V) (v : V) :
    Measurable (gaussianCavityDistance (G := G) (D := D) (p := p) U U' v) := by
  apply (continuous_traceNorm _).measurable.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have entry (S : Finset V) : Measurable (fun x : gaussianGraphSamples G D p ↦
      gaussianGraphCavityState (gaussianGraphRows x) S v i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_gaussianGraphCavityState S v))
  exact (entry U').sub (entry U)

theorem integrable_gaussianCavityDistance (hD : D ≠ 0) (hp : 1 < p)
    (U U' : Finset V) (v : V) (hv : v ∉ U) (hv' : v ∉ U') :
    Integrable (gaussianCavityDistance U U' v) (gaussianGraphLaw G D p) := by
  let _ : NeZero p := ⟨by omega⟩
  refine (integrable_const (2 : ℝ)).mono'
    (measurable_gaussianCavityDistance U U' v).aestronglyMeasurable ?_
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD hp] with x hx
  dsimp only [gaussianCavityDistance]
  rw [Real.norm_of_nonneg (Matrix.traceNorm_nonneg _)]
  exact traceNorm_sub_le_two
    (gaussianGraphCavityState_posSemidef _ _ _) (gaussianGraphCavityState_posSemidef _ _ _)
    (gaussianGraphCavityState_trace_one _ _ _ hv (hx U).ne')
    (gaussianGraphCavityState_trace_one _ _ _ hv' (hx U').ne')

/-- Average a bound for any integrable function of the normalized cavities
over the tensors outside the hole. The two readouts use the same probe. -/
theorem gaussianGraph_readout_error_bound_of_gap (hD : D ≠ 0) (hp : 1 < p)
    (U U' : Finset V) (v : V) (hv : v ∉ U) (hv' : v ∉ U')
    (cost : ℝ × ℝ → ℝ) (hmeas : Measurable cost) (hnonneg : ∀ z, 0 ≤ cost z)
    (gap : Matrix (Fin (Fintype.card (SiteIndex G D v))) (Fin (Fintype.card (SiteIndex G D v))) ℂ →
      Matrix (Fin (Fintype.card (SiteIndex G D v))) (Fin (Fintype.card (SiteIndex G D v))) ℂ → ℝ)
    (K : ℝ)
    (hgap : Integrable (fun x : gaussianGraphSamples G D p ↦
      gap (gaussianGraphCavityState (gaussianGraphRows x) U v) (gaussianGraphCavityState (gaussianGraphRows x) U' v))
      (gaussianGraphLaw G D p))
    (hprobe : ∀ (ρ σ : Matrix (Fin (Fintype.card (SiteIndex G D v)))
        (Fin (Fintype.card (SiteIndex G D v))) ℂ),
      ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
      Integrable (fun a ↦ cost (gaussianProbeTrace ρ a, gaussianProbeTrace σ a))
        (gaussianGraphSiteLaw G D p v) ∧
      (∫ a, cost (gaussianProbeTrace ρ a, gaussianProbeTrace σ a) ∂gaussianGraphSiteLaw G D p v) ≤
        K * gap ρ σ) :
    let error := fun x : gaussianGraphSamples G D p ↦
      cost (partialContraction (gaussianGraphRows x) (insert v U) /
        partialContraction (gaussianGraphRows x) U,
        partialContraction (gaussianGraphRows x) (insert v U') /
        partialContraction (gaussianGraphRows x) U')
    Integrable error (gaussianGraphLaw G D p) ∧
      (∫ x, error x ∂gaussianGraphLaw G D p) ≤
        K * ∫ x, gap (gaussianGraphCavityState (gaussianGraphRows x) U v)
          (gaussianGraphCavityState (gaussianGraphRows x) U' v) ∂gaussianGraphLaw G D p := by
  let _ : NeZero p := ⟨by omega⟩
  let μ := gaussianGraphLaw G D p
  let ν := gaussianGraphSiteLaw G D p v
  let μrest := gaussianGraphOutsideLaw G D p v
  let split := gaussianGraphSplit G D p v
  let err := fun x : gaussianGraphSamples G D p ↦
    cost (partialContraction (gaussianGraphRows x) (insert v U) /
      partialContraction (gaussianGraphRows x) U,
      partialContraction (gaussianGraphRows x) (insert v U') /
      partialContraction (gaussianGraphRows x) U')
  let f := fun x : gaussianGraphSamples G D p ↦
    gap (gaussianGraphCavityState (gaussianGraphRows x) U v) (gaussianGraphCavityState (gaussianGraphRows x) U' v)
  let bound := fun rest ↦ K * f (split.symm (rest, 0))
  change Integrable err μ ∧ (∫ x, err x ∂μ) ≤ K * ∫ x, f x ∂μ
  have hs := gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := p) v
  have hss : MeasurePreserving split.symm (μrest.prod ν) μ := hs.symm split
  have hgap_split (z) : f (split.symm z) = f (split.symm (z.1, 0)) := by
    dsimp only [f]
    rw [gaussianGraphCavityState_split_fresh U' v z.1 z.2,
      gaussianGraphCavityState_split_fresh U v z.1 z.2]
  have hbound_prod : Integrable (fun z ↦ bound z.1) (μrest.prod ν) := by
    have hcomp := (hss.integrable_comp_emb split.symm.measurableEmbedding).mpr (hgap.const_mul K)
    exact hcomp.congr (ae_of_all _ fun z ↦ congrArg (K * ·) (hgap_split z))
  have hbound : Integrable bound μrest :=
    hbound_prod.of_comp_fst (IsProbabilityMeasure.ne_zero ν)
  have hmeas_err : Measurable err := by
    dsimp only [err]
    exact hmeas.comp <| ((measurable_gaussianGraph_partialContraction (insert v U)).div
        (measurable_gaussianGraph_partialContraction U)).prodMk
      ((measurable_gaussianGraph_partialContraction (insert v U')).div
        (measurable_gaussianGraph_partialContraction U'))
  have hpos_rest := gaussianGraph_partialContractionOutside_ae_pos (G := G) hD hp U v hv
  have hpos_rest' := gaussianGraph_partialContractionOutside_ae_pos (G := G) hD hp U' v hv'
  have hcondition : ∀ᵐ rest ∂μrest, Integrable (fun a ↦ err (split.symm (rest, a))) ν ∧
      (∫ a, err (split.symm (rest, a)) ∂ν) ≤ bound rest := by
    filter_upwards [hpos_rest, hpos_rest'] with rest hrest hrest'
    let A := gaussianGraphRows (split.symm (rest, 0))
    have hreadout : (fun a ↦ err (split.symm (rest, a))) = fun a ↦
        cost (gaussianProbeTrace (gaussianGraphCavityState A U v) a,
          gaussianProbeTrace (gaussianGraphCavityState A U' v) a) := by
      funext a
      dsimp only [err]
      rw [gaussianGraph_readout_split_fresh U' v hv' hD rest a,
        gaussianGraph_readout_split_fresh U v hv hD rest a]
    rw [hreadout]
    exact hprobe (gaussianGraphCavityState A U v)
      (gaussianGraphCavityState A U' v) (gaussianGraphCavityState_posSemidef A _ _)
      (gaussianGraphCavityState_posSemidef A _ _)
      (gaussianGraphCavityState_trace_one _ U v hv hrest.ne')
      (gaussianGraphCavityState_trace_one _ U' v hv' hrest'.ne')
  have hlift := integral_fresh_site_bound μrest ν (hemeas :=
    (hmeas_err.comp split.symm.measurable).aestronglyMeasurable)
    (fun _ ↦ hnonneg _) hbound hcondition
  refine ⟨(hss.integrable_comp_emb split.symm.measurableEmbedding).mp hlift.1, ?_⟩
  rw [← hss.integral_comp' err]
  refine hlift.2.trans_eq ?_
  calc
    _ = ∫ z, bound z.1 ∂μrest.prod ν := by
      rw [integral_prod _ hbound_prod]
      simp [integral_const]
    _ = ∫ z, K * f (split.symm z) ∂μrest.prod ν := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      exact congrArg (K * ·) (hgap_split z).symm
    _ = _ := (hss.integral_comp' (K * f ·)).trans (integral_const_mul _ _)

private theorem gaussianGraph_readout_error_bound (hD : D ≠ 0) (hp : 1 < p)
    (U U' : Finset V) (v : V) (hv : v ∉ U) (hv' : v ∉ U')
    (cost : ℝ × ℝ → ℝ) (hmeas : Measurable cost) (hnonneg : ∀ z, 0 ≤ cost z)
    (hprobe : ∀ (ρ σ : Matrix (Fin (Fintype.card (SiteIndex G D v)))
        (Fin (Fintype.card (SiteIndex G D v))) ℂ),
      ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
      Integrable (fun a ↦ cost (gaussianProbeTrace ρ a, gaussianProbeTrace σ a))
        (gaussianGraphSiteLaw G D p v) ∧
      (∫ a, cost (gaussianProbeTrace ρ a, gaussianProbeTrace σ a) ∂gaussianGraphSiteLaw G D p v) ≤
        ((p : ℝ) / (p - 1)) * Matrix.traceNorm (σ - ρ)) :
    let error := fun x : gaussianGraphSamples G D p ↦
      cost (partialContraction (gaussianGraphRows x) (insert v U) /
        partialContraction (gaussianGraphRows x) U,
        partialContraction (gaussianGraphRows x) (insert v U') /
        partialContraction (gaussianGraphRows x) U')
    Integrable error (gaussianGraphLaw G D p) ∧
      (∫ x, error x ∂gaussianGraphLaw G D p) ≤
        ((p : ℝ) / (p - 1)) * ∫ x, gaussianCavityDistance U U' v x ∂gaussianGraphLaw G D p :=
  gaussianGraph_readout_error_bound_of_gap hD hp U U' v hv hv' cost hmeas hnonneg
    (fun ρ σ ↦ Matrix.traceNorm (σ - ρ)) _ (integrable_gaussianCavityDistance hD hp U U' v hv hv') hprobe

set_option maxHeartbeats 600000 in
/-- Conditional averaging of `lem:probe` for two actual cavity readouts. -/
theorem gaussianGraph_log_insert_bound (hD : D ≠ 0) (hp : 1 < p)
    (U U' : Finset V) (v : V) (hv : v ∉ U) (hv' : v ∉ U') :
    let error := fun x : gaussianGraphSamples G D p ↦
      |Real.log (partialContraction (gaussianGraphRows x) (insert v U') /
        partialContraction (gaussianGraphRows x) U') -
       Real.log (partialContraction (gaussianGraphRows x) (insert v U) /
        partialContraction (gaussianGraphRows x) U)|
    Integrable error (gaussianGraphLaw G D p) ∧
      (∫ x, error x ∂gaussianGraphLaw G D p) ≤
        ((p : ℝ) / (p - 1)) * ∫ x, gaussianCavityDistance U U' v x ∂gaussianGraphLaw G D p :=
  gaussianGraph_readout_error_bound (G := G) hD hp U U' v hv hv'
    (fun z ↦ |Real.log z.2 - Real.log z.1|)
    (continuous_abs.measurable.comp (measurable_snd.log.sub measurable_fst.log))
    (fun _ ↦ abs_nonneg _) (gaussian_log_probe_integrable_and_bound hp)

set_option maxHeartbeats 600000 in
/-- Conditional averaging of the relative readout estimate used for `Q-1`. -/
theorem gaussianGraph_relative_insert_bound (hD : D ≠ 0) (hp : 1 < p)
    (U U' : Finset V) (v : V) (hv : v ∉ U) (hv' : v ∉ U') :
    let error := fun x : gaussianGraphSamples G D p ↦
      |(partialContraction (gaussianGraphRows x) (insert v U') /
          partialContraction (gaussianGraphRows x) U') /
        (partialContraction (gaussianGraphRows x) (insert v U) /
          partialContraction (gaussianGraphRows x) U) - 1|
    Integrable error (gaussianGraphLaw G D p) ∧
      (∫ x, error x ∂gaussianGraphLaw G D p) ≤
        ((p : ℝ) / (p - 1)) * ∫ x, gaussianCavityDistance U U' v x ∂gaussianGraphLaw G D p :=
  gaussianGraph_readout_error_bound (G := G) hD hp U U' v hv hv'
    (fun z ↦ |z.2 / z.1 - 1|)
    (continuous_abs.measurable.comp ((measurable_snd.div measurable_fst).sub_const 1))
    (fun _ ↦ abs_nonneg _) (fun ρ σ hρ hσ htr _ ↦
      gaussian_relative_probe_integrable_and_bound hp ρ σ hρ hσ.isHermitian htr)

end GraphComparison

section Torus

variable {L D p : ℕ} [NeZero L] [Fact (1 < L)]

/-- Actual-prefix locality on a fixed square torus, for the law and the
deterministic retained sets in the paper. -/
def TorusActualPrefixLocality (L D p : ℕ) [NeZero L] [Fact (1 < L)] (C β : ℝ) : Prop :=
  ∀ (i : Fin (L * L)) (r : ℕ), 0 < r → (r : ℝ) < (L : ℝ) / 4 →
    (∫ x, gaussianCavityDistance (rowMajorPrefix L i) (localRowMajorPrefix i r)
      ((rowMajorIndex L).symm i) x ∂gaussianGraphLaw (torusGraph L L) D p) ≤
      C * ((4 * (r : ℝ) + 4) * Real.exp (-β * r))

theorem torus_gaussian_prefix_accuracy (hD : 0 < D) (hp : 1 < p)
    {C β ε η : ℝ} (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε) (hη : 0 < η)
    (hlocality : TorusActualPrefixLocality L D p C β) :
    let r := prefixRadius (L * L) (((p : ℝ) / (p - 1)) * C) β ε η
    (gaussianGraphLaw (torusGraph L L) D p).real {x |
      |torusPrefixEstimate (gaussianGraphRows x) r - torusFullWeight (gaussianGraphRows x)| >
        ε * torusFullWeight (gaussianGraphRows x)} ≤ η := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hκ : 0 < (p : ℝ) / (p - 1) := by positivity
  refine torusPrefixEstimate_probability_reduction _ gaussianGraphRows hD (by omega)
    (mul_pos hκ hC) hβ hε hη (gaussianGraph_partialContraction_ae_pos hD.ne' hp) ?_
  dsimp only
  intro hlocal i
  let r := prefixRadius (L * L) (((p : ℝ) / (p - 1)) * C) β ε η
  let v := (rowMajorIndex L).symm i
  have h := gaussianGraph_log_insert_bound (G := torusGraph L L) hD.ne' hp
    (rowMajorPrefix L i) (localRowMajorPrefix i r) v
    (root_not_mem_rowMajorPrefix L i) (root_not_mem_localRowMajorPrefix i r)
  exact ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left
    (hlocality i r (prefixRadius_pos _ _ _ _ _) ((useLocalPrefix_iff L r).mp hlocal)) hκ.le).trans_eq
      (mul_assoc _ _ _).symm)⟩

end Torus
end PEPSProofs
