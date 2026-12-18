import PEPSProofs.AmplitudeFinitePowersFreshVariance
import PEPSProofs.StripLogRestoration

/-! A conditional Gaussian probe detects purity even with an arbitrary outside scale. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open QICLean.ComplexGaussian ReadoutBorn
open scoped ENNReal Matrix ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem probe_mean_one (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∫ x, gaussianProbeTrace ρ x ∂law (Fin 1 × I)) = 1 := by
  have hp := (gaussianProbeTrace_ae_pos_of_pos one_pos ρ hρ ht).mono fun _ h ↦ h.le
  rw [integral_eq_lintegral_of_nonneg_ae hp (measurable_gaussianProbeTrace ρ).aestronglyMeasurable,
    lintegral_gaussianProbeTrace_eq_one one_pos ρ hρ ht, ENNReal.toReal_one]

theorem probe_scaled_square (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (c : ℝ) :
    (∫ x, (c * gaussianProbeTrace ρ x - 1) ^ 2 ∂law (Fin 1 × I)) =
      c ^ 2 * purity ρ + (c - 1) ^ 2 := by
  have hi : Integrable (gaussianProbeTrace ρ) (law (Fin 1 × I)) := by
    by_contra h
    exact one_ne_zero ((probe_mean_one hρ ht).symm.trans (integral_undef h))
  obtain ⟨hs, he⟩ := probe_variance hρ ht
  have h (x : Row I) : (c * gaussianProbeTrace ρ x - 1) ^ 2 =
      c ^ 2 * (gaussianProbeTrace ρ x - 1) ^ 2 + 2 * c * (c - 1) *
        (gaussianProbeTrace ρ x - 1) + (c - 1) ^ 2 := by ring
  have hl := (hi.sub' (integrable_const 1)).const_mul (2 * c * (c - 1))
  have ha : Integrable (fun x ↦ c ^ 2 * (gaussianProbeTrace ρ x - 1) ^ 2 +
      2 * c * (c - 1) * (gaussianProbeTrace ρ x - 1)) (law (Fin 1 × I)) :=
    (hs.const_mul _).add hl
  simp_rw [h]
  rw [integral_add ha (integrable_const _),
    integral_add (hs.const_mul (c ^ 2)) hl, integral_const_mul, he, integral_const_mul,
    integral_sub hi (integrable_const _), probe_mean_one hρ ht,
    integral_const, integral_const, probReal_univ, one_smul, one_smul]
  ring

theorem probe_purity_le (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (c : ℝ) :
    purity ρ ≤ 2 * ∫ x, (c * gaussianProbeTrace ρ x - 1) ^ 2 ∂law (Fin 1 × I) := by
  rw [probe_scaled_square hρ ht]
  obtain ⟨hp, hq⟩ := purity_range hρ ht
  linarith only [mul_nonneg hp (sq_nonneg (2 * c - 1)),
    mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (c - 1))]

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} [NeZero D] {U S T : Finset V} {v : V}

theorem rescaled_readout (hv : v ∉ U) (r : gaussianGraphOutsideSamples G D 1 v)
    (a : gaussianGraphSiteSample G D 1 v) :
    let e := gaussianGraphSplit G D 1 v
    0 < partition U (e.symm (r, a)) → 0 < partition {v} (e.symm (r, a)) →
    rescaled (insert v U) {v} (e.symm (r, a)) =
      unitPatchNorm (gaussianGraphRows (e.symm (r, 0))) U * gaussianProbeTrace (outsideCavity U v r) a := by
  intro e hU hV
  let x := e.symm (r, a)
  let y := e.symm (r, 0)
  have ht : partition (insert v U) x / partition U x = gaussianProbeTrace (outsideCavity U v r) a :=
    gaussianGraph_readout_split_fresh U v hv (NeZero.ne D) r a
  have hp : (∏ w ∈ U, partition {w} x) = ∏ w ∈ U, partition {w} y := by
    refine Finset.prod_congr rfl fun w hw ↦ partition_fresh ?_ r a
    exact fun h ↦ hv ((Finset.mem_singleton.mp h).symm ▸ hw)
  rw [rescaled, Finset.prod_singleton, ← singleton_rowScale]
  change partition (insert v U) x / (∏ w ∈ insert v U, partition {w} x) * partition {v} x =
    partition U y / (∏ w ∈ U, partition {w} y) * _
  rw [Finset.prod_insert hv, mul_comm (partition {v} x), ← div_div,
    div_mul_cancel₀ _ hV.ne', hp, (div_eq_iff hU.ne').mp ht, show partition U x = partition U y from
    partition_fresh hv r a]
  ring

theorem outside_rescaled_bound (hv : v ∉ U) :
    let e := gaussianGraphSplit G D 1 v
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D 1 v,
      purity (outsideCavity U v r) ≤ 2 *
        ∫ a, (rescaled (insert v U) {v} (e.symm (r, a)) - 1) ^ 2 ∂gaussianGraphSiteLaw G D 1 v := by
  intro e
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have ha := hs.quasiMeasurePreserving.ae ((partition_positive (G := G) (D := D) U).and
    (partition_positive {v}))
  filter_upwards [Measure.ae_ae_of_ae_prod ha, outside_state (G := G) (NeZero.ne D) v U]
    with r hr ht
  refine (probe_purity_le (gaussianGraphCavityState_posSemidef _ _ _) ht.1
    (unitPatchNorm (gaussianGraphRows (e.symm (r, 0))) U)).trans_eq ?_
  refine congrArg (2 * ·) (integral_congr_ae ?_)
  filter_upwards [hr] with a h
  rw [rescaled_readout hv r a h.1 h.2]
  rfl

open TNLean.PEPS (TorusVertex torusGraph)
variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L
variable {A : Finset (TorusVertex L L)} {u : TorusVertex L L}

theorem mean_cavity_rescaled (hu : u ∉ A) :
    (∫ x, cavityP A u x ∂gaussianGraphLaw TG D 1) ≤
      2 * (energy TG D (insert u A).powerset / singletonFactor D ^ A.card - 1) := by
  let e := gaussianGraphSplit TG D 1 u
  let F := fun x : gaussianGraphSamples TG D 1 ↦ (rescaled (insert u A) {u} x - 1) ^ 2
  have hs := (gaussianGraphSplit_measurePreserving (G := TG) (D := D) (p := 1) u).symm e
  obtain ⟨hi, he⟩ := rescaled_variance (D := D) hu
  have hm := (hs.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  unfold cavityP
  rw [← mean_outside, ← he, ← hs.integral_comp' F, integral_prod (fun z ↦ F (e.symm z)) hm, ← integral_const_mul]
  exact integral_mono_ae (outside_purity (NeZero.ne D) u A).1
    (hm.integral_prod_left.const_mul _) (outside_rescaled_bound hu)

end PEPSProofs.AmplitudeFinitePowers
