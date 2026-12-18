import PEPSProofs.AmplitudeFinitePowersChain

/-! Return from the discrepancy of the insertion ratio to its centered second moment under the original law. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ManyBody (Edge)
open TNLean.PEPS (IncidentEdge)
open ReadoutBorn
open scoped Matrix ComplexConjugate

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ} {O A : Finset V}
variable {P S B I : Finset V} {v : V} {k : ℕ}
open QICLean.ComplexGaussian
open scoped ComplexOrder

theorem probe_fourth {J : Type*} [Fintype J] [DecidableEq J] {ρ : Matrix J J ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let f := fun x : Sample (Fin 1 × J) ↦ gaussianProbeTrace ρ x ^ 4
    Integrable f (law (Fin 1 × J)) ∧ (∫ x, f x ∂law (Fin 1 × J)) ≤ 24 := by
  intro f
  have hm : Measurable f := (measurable_gaussianProbeTrace ρ).pow_const _
  have hp : ∀ᵐ x ∂law (Fin 1 × J), 0 ≤ f x := ae_of_all _ fun _ ↦ by unfold f; positivity
  have hh : (∫⁻ x, ENNReal.ofReal (f x) ∂law (Fin 1 × J)) ≤ ENNReal.ofReal 24 := by
    have h := gaussianProbeTrace_rpow_lintegral_le_gamma (p := 1) one_pos ρ hρ ht
      (s := ((4 : ℕ) : ℝ)) (Or.inr (by norm_num)) (by norm_num)
    rw [Nat.cast_one, add_comm, Real.Gamma_nat_eq_factorial, Real.one_rpow, Real.Gamma_one] at h
    simpa only [Real.rpow_natCast, one_mul, div_one, show ((4 : ℕ).factorial : ℝ) = 24 by
      norm_num [Nat.factorial]] using h
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
    (hh.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

variable [NeZero D]

theorem readRatio_split (hv : v ∉ O) (r : gaussianGraphOutsideSamples G D 1 v)
    (a : gaussianGraphSiteSample G D 1 v) :
    readRatio O v ((gaussianGraphSplit G D 1 v).symm (r, a)) =
      gaussianProbeTrace (outsideCavity O v r) a := by
  exact gaussianGraph_readout_split_fresh O v hv (NeZero.ne D) r a

theorem readRatio_fourth (hv : v ∉ O) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x ↦ readRatio O v x ^ 4
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 24 := by
  intro μ f
  let e := gaussianGraphSplit G D 1 v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have hm : Measurable f := (readRatio_measurable _ _).pow_const _
  have h := integral_fresh_site_bound (gaussianGraphOutsideLaw G D 1 v)
    (gaussianGraphSiteLaw G D 1 v) (error := f ∘ e.symm)
    (hm.comp e.symm.measurable).aestronglyMeasurable (fun _ ↦ by simp only [Function.comp_apply, f]; positivity)
    (integrable_const 24) (by
      filter_upwards [outside_state (G := G) (NeZero.ne D) v O] with r ht
      simp only [f, Function.comp_apply, e, readRatio_split hv]
      exact probe_fourth (gaussianGraphCavityState_posSemidef _ _ _) ht.1)
  refine ⟨(hs.integrable_comp_emb e.symm.measurableEmbedding).mp h.1, ?_⟩
  rw [← hs.integral_comp' f]
  simpa only [Function.comp_apply, integral_const, probReal_univ, one_smul] using h.2

theorem readRatio_variance (hv : v ∉ O) :
    let μ := gaussianGraphLaw G D 1
    let f := fun x ↦ (readRatio O v x - 1) ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ x, cavityP O v x ∂μ := by
  intro μ f
  let e := gaussianGraphSplit G D 1 v
  let ν := gaussianGraphSiteLaw G D 1 v
  have hs := (gaussianGraphSplit_measurePreserving (G := G) (D := D) (p := 1) v).symm e
  have hm : Measurable f := ((readRatio_measurable _ _).sub measurable_const).pow_const _
  have hc : ∀ᵐ r ∂gaussianGraphOutsideLaw G D 1 v,
      Integrable (fun a ↦ f (e.symm (r, a))) ν ∧
      (∫ a, f (e.symm (r, a)) ∂ν) = purity (outsideCavity O v r) := by
    filter_upwards [outside_state (G := G) (NeZero.ne D) v O] with r ht
    simp only [f, e, readRatio_split hv]
    exact probe_variance (gaussianGraphCavityState_posSemidef _ _ _) ht.1
  have hi := (integral_fresh_site_bound (gaussianGraphOutsideLaw G D 1 v) ν
    (error := f ∘ e.symm) (hm.comp e.symm.measurable).aestronglyMeasurable
    (fun _ ↦ sq_nonneg _) (outside_purity (G := G) (NeZero.ne D) v O).1
    (hc.mono fun _ h ↦ ⟨h.1, h.2.le⟩)).1
  refine ⟨(hs.integrable_comp_emb e.symm.measurableEmbedding).mp hi, ?_⟩
  unfold cavityP μ
  rw [← mean_outside, ← hs.integral_comp' f, integral_prod (fun z ↦ f (e.symm z)) hi]
  exact integral_congr_ae (hc.mono fun _ h ↦ h.2)

theorem discrepancy_variance {a : ℝ} (ha : 0 < a) :
    (a - 1) ^ 2 ≤ 2 * (discrepancy a 1 + |discrepancy a 1 * a ^ 2|) := by
  obtain ⟨hn, hu⟩ := discrepancy_range ha zero_lt_one
  have he : |a - 1| = discrepancy a 1 * (a + 1) :=
    (div_mul_cancel₀ _ (by positivity : a + 1 ≠ 0)).symm
  rw [← sq_abs (a - 1), he, mul_pow, abs_of_nonneg (mul_nonneg hn (sq_nonneg a))]
  refine (mul_le_mul_of_nonneg_right (show discrepancy a 1 ^ 2 ≤ discrepancy a 1 by nlinarith) (sq_nonneg (a + 1))).trans ?_
  nlinarith only [mul_nonneg hn (sq_nonneg (a - 1))]

theorem mean_cavity_of_deviation (hv : v ∉ O) {b : ℝ}
    (hb : (∫ x, deviation O v x ∂gaussianGraphLaw G D 1) ≤ b) :
    (∫ x, cavityP O v x ∂gaussianGraphLaw G D 1) ≤ 2 * (b + Real.sqrt (b * 24)) := by
  let μ := gaussianGraphLaw G D 1
  let f := deviation (G := G) (D := D) O v
  let g := fun x : gaussianGraphSamples G D 1 ↦ readRatio O v x ^ 2
  have hi := deviation_integrable (G := G) (D := D) O v
  have hsq : ∀ᵐ x ∂μ, f x ^ 2 ≤ f x := by
    filter_upwards [readRatio_pos O v] with x hx
    have hr : 0 ≤ f x ∧ f x ≤ 1 := discrepancy_range hx zero_lt_one
    nlinarith [hr.1, hr.2]
  have hf : Integrable (fun x ↦ f x ^ 2) μ :=
    hi.mono' ((deviation_measurable _ _).pow_const _).aestronglyMeasurable
      (hsq.mono fun x hx ↦ (Real.norm_of_nonneg (sq_nonneg (f x))).le.trans hx)
  have hg : Integrable (fun x ↦ g x ^ 2) μ ∧ (∫ x, g x ^ 2 ∂μ) ≤ 24 := by
    simpa only [g, ← pow_mul, show 2 * 2 = 4 from rfl] using readRatio_fourth (G := G) (D := D) hv
  obtain ⟨hj, hj'⟩ := abs_pair_bound hf hg.1
  obtain ⟨hvar, he⟩ := readRatio_variance (G := G) (D := D) hv
  rw [← he]
  refine (integral_mono_ae hvar ((hi.add hj).const_mul 2) ?_).trans ?_
  · filter_upwards [readRatio_pos O v] with x hx
    exact discrepancy_variance hx
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi hj]
  refine mul_le_mul_of_nonneg_left (add_le_add hb (hj'.trans (Real.sqrt_le_sqrt ?_))) (by norm_num)
  exact mul_le_mul ((integral_mono_ae hf hi hsq).trans hb) hg.2
    (integral_nonneg fun _ ↦ sq_nonneg _) ((integral_nonneg fun _ ↦ sq_nonneg _).trans
      ((integral_mono_ae hf hi hsq).trans hb))

end PEPSProofs.AmplitudeFinitePowers
