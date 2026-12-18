import PEPSProofs.AmplitudeFinitePowersFreshProbe
import PEPSProofs.AmplitudeFinitePowersShortPath

/-! Moments of the contraction with all site radii removed. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ProbabilityTheory QICLean.ComplexGaussian ReadoutBorn
open scoped ENNReal Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {U S T : Finset V} {v : V}

/-- Remove every site radius. The random variable here is a function of the directions alone. -/
def unitZ (U : Finset V) (x : gaussianGraphSamples G D 1) :=
  unitPatchNorm (gaussianGraphRows x) U

theorem unit_moment (U : Finset V) (k : ℕ) :
    (∫ x, partition U x ^ k ∂gaussianGraphLaw G D 1) =
      (∏ w ∈ U, ∫ x, rowScale x ^ k ∂gaussianGraphSiteLaw G D 1 w) *
        ∫ x, unitZ U x ^ k ∂gaussianGraphLaw G D 1 := by
  have hd : Disjoint U ∅ := by simp
  have he := rescaled_extend (G := G) (D := D) U hd k
  rw [Finset.union_empty] at he
  refine (integral_congr_ae ((rescaled_full _).symm.mono fun _ h ↦ congrArg (· ^ k) h)).trans ?_
  simpa only [rescaled, Finset.prod_empty, mul_one, unitZ] using he

theorem unit_mean (U : Finset V) :
    (∫ x, unitZ U x ∂gaussianGraphLaw G D 1) = 1 := by
  simpa only [pow_one, partition_one, gaussianGraphSiteLaw, rowScale_mean,
    Finset.prod_const_one, one_mul] using (unit_moment (G := G) (D := D) U 1).symm

theorem unit_integrable (U : Finset V) (k : ℕ) :
    Integrable (fun x ↦ unitZ U x ^ k) (gaussianGraphLaw G D 1) := by
  by_contra h
  have he := unit_moment (G := G) (D := D) U k
  rw [integral_undef h, mul_zero] at he
  have hp := (partition_positive (G := G) (D := D) U).mono fun _ hx ↦ pow_pos hx k
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ hx ↦ hx.le)
    (partition_moment U k).1).mp he
  obtain ⟨x, hx, hy⟩ := (hp.and hz).exists
  exact hx.ne' hy

theorem unit_square_lower (U : Finset V) :
    1 ≤ ∫ x, unitZ U x ^ 2 ∂gaussianGraphLaw G D 1 := by
  have hi : Integrable (unitZ U) (gaussianGraphLaw G D 1) := by
    simpa only [pow_one] using unit_integrable (G := G) (D := D) U 1
  have he := (centered_square hi (unit_integrable U 2)).2
  rw [unit_mean] at he
  have hn := integral_nonneg (f := fun x ↦ (unitZ U x - 1) ^ 2)
    (μ := gaussianGraphLaw G D 1) (fun _ ↦ sq_nonneg _)
  linarith

theorem fresh_integrable (hv : v ∉ U) :
    Integrable (fun x ↦ rescaled (insert v U) {v} x ^ 2) (gaussianGraphLaw G D 1) := by
  by_contra h
  have he := partition_radial (G := G) (D := D) hv 2
  rw [integral_undef h, mul_zero] at he
  have hp := (partition_positive (G := G) (D := D) (insert v U)).mono fun _ hx ↦ pow_pos hx 2
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ hx ↦ hx.le)
    (partition_energy _).1).mp he
  obtain ⟨x, hx, hy⟩ := (hp.and hz).exists
  exact hx.ne' hy

theorem probe_second {I : Type*} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∫ x, gaussianProbeTrace ρ x ^ 2 ∂law (Fin 1 × I)) = 1 + purity ρ := by
  have hi : Integrable (gaussianProbeTrace ρ) (law (Fin 1 × I)) := by
    by_contra h
    exact one_ne_zero ((probe_mean_one hρ ht).symm.trans (integral_undef h))
  obtain ⟨hs, he⟩ := probe_variance hρ ht
  have hh (x : Row I) : gaussianProbeTrace ρ x ^ 2 =
      (gaussianProbeTrace ρ x - 1) ^ 2 + (2 * gaussianProbeTrace ρ x - 1) := by ring
  simp_rw [hh]
  rw [integral_add hs ((hi.const_mul 2).sub' (integrable_const 1)), he,
    integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul, probe_mean_one hρ ht,
    integral_const, probReal_univ, one_smul]
  ring

omit [NeZero D] in
theorem unit_fresh (hv : v ∉ U) (r : gaussianGraphOutsideSamples G D 1 v)
    (a : gaussianGraphSiteSample G D 1 v) :
    let e := gaussianGraphSplit G D 1 v
    unitZ U (e.symm (r, a)) = unitZ U (e.symm (r, 0)) := by
  intro e
  refine congrArg₂ (· / ·) (partition_fresh hv r a) ?_
  refine Finset.prod_congr rfl fun w hw ↦ partition_fresh ?_ r a
  exact fun h ↦ hv ((Finset.mem_singleton.mp h).symm ▸ hw)

theorem unit_condition (hv : v ∉ U) :
    let e := gaussianGraphSplit G D 1 v
    let ν := gaussianGraphSiteLaw G D 1 v
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 1 v,
      (∫ a, rescaled (insert v U) {v} (e.symm (r, a)) ^ 2 ∂ν) =
        ∫ a, unitZ U (e.symm (r, a)) ^ 2 * (1 + cavityP U v (e.symm (r, a))) ∂ν := by
  intro e ν
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have ha := hs.quasiMeasurePreserving.ae ((partition_positive (G := G) (D := D) U).and
    (partition_positive {v}))
  filter_upwards [Measure.ae_ae_of_ae_prod ha, outside_state (G := G) (NeZero.ne D) v U]
    with r hr ht
  let c := unitZ U (e.symm (r, 0))
  have he : ∀ᵐ a ∂ν, rescaled (insert v U) {v} (e.symm (r, a)) ^ 2 =
      c ^ 2 * gaussianProbeTrace (outsideCavity U v r) a ^ 2 := by
    filter_upwards [hr] with a h
    rw [rescaled_readout hv r a h.1 h.2, mul_pow]
    rfl
  have hp (a : gaussianGraphSiteSample G D 1 v) :
      cavityP U v (e.symm (r, a)) = purity (outsideCavity U v r) :=
    congrArg purity (gaussianGraphCavityState_split_fresh U v r a)
  have hc (a : gaussianGraphSiteSample G D 1 v) : unitZ U (e.symm (r, a)) = c := unit_fresh hv r a
  simp_rw [hc, hp]
  rw [integral_congr_ae he, integral_const_mul, integral_const, probReal_univ, one_smul]
  exact congrArg (c ^ 2 * ·) (probe_second (gaussianGraphCavityState_posSemidef _ _ _) ht.1)

theorem unit_switch (hv : v ∉ U) :
    let μ := gaussianGraphLaw G D 1
    (∫ x, rescaled (insert v U) {v} x ^ 2 ∂μ) =
      (∫ x, unitZ U x ^ 2 ∂μ) + ∫ x, unitZ U x ^ 2 * cavityP U v x ∂μ := by
  intro μ
  let e := gaussianGraphSplit G D 1 v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have split (F : gaussianGraphSamples G D 1 → ℝ) (hF : Integrable F μ) :
      (∫ x, F x ∂μ) = ∫ r, ∫ a, F (e.symm (r, a)) ∂gaussianGraphSiteLaw G D 1 v
        ∂gaussianGraphOutsideLaw G D 1 v :=
    (hs.integral_comp' F).symm.trans
      (integral_prod (fun z ↦ F (e.symm z)) ((hs.integrable_comp_emb e.symm.measurableEmbedding).mpr hF))
  obtain ⟨hi, hr⟩ := cavityP_split (G := G) (D := D) U v
  have hz := unit_integrable (G := G) (D := D) U 2
  have hp := hz.mul_bdd hi.aestronglyMeasurable (c := 1) (by
    filter_upwards [hr] with x hx
    exact (Real.norm_of_nonneg hx.1).le.trans hx.2)
  rw [← integral_add hz hp]
  have hu : Integrable (fun x ↦ unitZ U x ^ 2 * (1 + cavityP U v x)) μ := by
    simp only [mul_add, mul_one]
    exact hz.add hp
  refine (split _ (fresh_integrable hv)).trans ((integral_congr_ae
    (unit_condition (G := G) (D := D) hv)).trans ((split _ hu).symm.trans ?_))
  simp only [mul_add, mul_one]
  rfl

end PEPSProofs.AmplitudeFinitePowers
