import PEPSProofs.CheckerboardMixedScalar

/-! Apply the scalar bound to the two original trace denominators after resampling the same root. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut)
open CheckerboardStar

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

theorem cbMixed_trace_slice {p : ℕ} [NeZero p] (hm : x ∈ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (u : gaussianGraphSiteSample G 6 p x) :
    cbWardTrace c x hx H U h (cbWardReplace x z u) = (cbWardRows c x : ℝ) *
      gaussianProbeTrace (cbWardActive c x hx H U h z)
        (checkerboardSliceSample c x hx (h ⟨x, hm⟩) u) := by
  let y := cbWardReplace x z u
  have he := (checkerboardGraphRoot_fullSlice_normalized_traces c x hx H U h hm hu y
    ((c.fullDeletion x).cutState (bornDefectRows (gaussianGraphRows y) H h) U)).1
  have ha := checkerboardRootInputCoefficient_congr_off_root c x hx _ _ U
    (cbWard_replace_defect x H h z u)
  rw [show y x = u from cbWard_replace_root x z u, ha] at he
  exact he

theorem cbMixed_trace_full {p : ℕ} [NeZero p] (hm : x ∉ H) (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (u : gaussianGraphSiteSample G 6 p x) :
    cbWardTrace c x hx H U h (cbWardReplace x z u) = (cbWardRows c x : ℝ) *
      gaussianProbeTrace (cbWardActive c x hx H U h z) (checkerboardFullSample c x hx u) := by
  let y := cbWardReplace x z u
  let K := (c.fullDeletion x).cutState (bornDefectRows (gaussianGraphRows y) H h) U
  have ha : checkerboardRootInputCoefficient c x hx K = cbWardActive c x hx H U h z :=
    checkerboardRootInputCoefficient_congr_off_root c x hx _ _ U (cbWard_replace_defect x H h z u)
  change (checkerboardInsertion c x hx (activeGram (bornDefectRows (gaussianGraphRows y) H h) x)
    K).trace.re = _
  rw [checkerboard_unmeasuredRoot_gram _ H h x hm, checkerboardInsertion_trace_fullSample c x hx U hu,
    show y x = u from cbWard_replace_root x z u, ← ha]
  rfl

theorem cbMixed_score_identity {d w a b t k : ℝ} (hk : k ≠ 0) (he : t = k * d) :
    6 * w / t ^ 2 * (k * a - k * b) ^ 2 = 6 * w * ((a - b) ^ 2 / d ^ 2) := by
  rw [he, ← mul_sub, mul_pow, mul_pow, div_mul_eq_mul_div, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hk)]
  ring

def CbMixedScalarSite {p : ℕ} (h : H → Fin p) (z : gaussianGraphSamples G 6 p) (θ C : ℝ) :=
  Integrable (fun u ↦ cbWardScalarScore c x hx H U B θ h (cbWardReplace x z u))
      (gaussianGraphSiteLaw G 6 p x) ∧
    cbWardRootMean x (cbWardScalarScore c x hx H U B θ h) z ≤
      6 * C * checkerboardInputScore c x hx H U B false h z

theorem cbMixed_score_site {p : ℕ} (h : H → Fin p) (z : gaussianGraphSamples G 6 p)
    {k : ℕ} (g : gaussianGraphSiteSample G 6 p x → Sample (Fin k × cbWardFresh c x))
    (r : gaussianGraphSiteSample G 6 p x → ℝ) {θ C : ℝ}
    (ha : ∀ u, cbWardTrace c x hx H U h (cbWardReplace x z u) = (cbWardRows c x : ℝ) *
      gaussianProbeTrace (cbWardActive c x hx H U h z) (g u))
    (hb : ∀ u, cbWardTrace c x hx H B h (cbWardReplace x z u) = (cbWardRows c x : ℝ) *
      gaussianProbeTrace (cbWardActive c x hx H B h z) (g u))
    (hr : ∀ u, cbWardDenom c x hx H U θ h (cbWardReplace x z u) = (cbWardRows c x : ℝ) * r u) :
    let D := cbWardActive c x hx H U h z - cbWardActive c x hx H B h z
    let ν := gaussianGraphSiteLaw G 6 p x
    let q := fun u ↦ gaussianProbeTrace D (g u) ^ 2 / r u ^ 2
    Integrable q ν ∧ (∫ u, q u ∂ν) ≤ C * ‖D‖ ^ 2 →
    CbMixedScalarSite c x hx H U B h z θ C := by
  intro D ν q hp
  let w := bornTiltWeight (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  have hw : 0 ≤ w := bornTiltWeight_nonneg _ _ _ _
  have he : (fun u ↦ cbWardScalarScore c x hx H U B θ h (cbWardReplace x z u)) =
      fun u ↦ 6 * w * q u := by
    funext u
    unfold cbWardScalarScore
    rw [cbWard_replace_born, ha, hb, cbMixed_score_identity (by unfold cbWardRows; positivity) (hr u)]
    simp only [q, w, D, gaussianProbeTrace, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  unfold CbMixedScalarSite cbWardRootMean
  rw [he, integral_const_mul]
  refine ⟨hp.1.const_mul _, (mul_le_mul_of_nonneg_left hp.2 (by positivity : 0 ≤ 6 * w)).trans_eq ?_⟩
  rw [← cbCurve_input_size c x hx H U B, Matrix.frobenius_norm_transpose]
  unfold D w
  ring

theorem cbMixed_full_denominator {p : ℕ} [NeZero p] (hu : x ∈ U) (h : H → Fin p)
    (z : gaussianGraphSamples G 6 p) (u : gaussianGraphSiteSample G 6 p x) :
    cbWardDenom c x hx H U 0 h (cbWardReplace x z u) = (cbWardRows c x : ℝ) *
      gaussianProbeTrace (cbWardFull c x hx U z) (checkerboardFullSample c x hx u) := by
  have he := cbCurve_site_reference c x hx U hu z u
  rw [cbCurveRead, cbCurve_probe, Matrix.transpose_transpose, div_eq_iff
    (by unfold cbWardRows; positivity : (cbWardRows c x : ℝ) ≠ 0)] at he
  simpa only [cbWardDenom, zero_mul, sub_zero, one_mul, zero_add, mul_comm] using he

theorem cbMixed_score_retained {p : ℕ} (h : H → Fin p) (z : gaussianGraphSamples G 6 p)
    {k : ℕ} (hk : 2 < k)
    {g : gaussianGraphSiteSample G 6 p x → Sample (Fin k × cbWardFresh c x)}
    (hg : MeasurePreserving g (gaussianGraphSiteLaw G 6 p x) (law _))
    (ha : ∀ u, cbWardTrace c x hx H U h (cbWardReplace x z u) = (cbWardRows c x : ℝ) *
      gaussianProbeTrace (cbWardActive c x hx H U h z) (g u))
    (hb : ∀ u, cbWardTrace c x hx H B h (cbWardReplace x z u) = (cbWardRows c x : ℝ) *
      gaussianProbeTrace (cbWardActive c x hx H B h z) (g u))
    (hT : (cbWardActive c x hx H U h z).PosSemidef) (ht : (cbWardActive c x hx H U h z).trace = 1)
    (hd : (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z).trace = 0) :
    CbMixedScalarSite c x hx H U B h z 1 (cbMixedScalarMoment k / k) := by
  let T := cbWardActive c x hx H U h z
  let D := T - cbWardActive c x hx H B h z
  refine cbMixed_score_site c x hx H U B h z g (fun u ↦ gaussianProbeTrace T (g u)) ha hb ?_ ?_
  · intro u
    simpa only [cbWardDenom, one_mul, sub_self, zero_mul, add_zero] using ha u
  exact cbCurve_pull_mean hg (f := fun a ↦ gaussianProbeTrace D a ^ 2 / gaussianProbeTrace T a ^ 2)
    (cbMixed_scalar_same hk hd hT ht)

theorem cbMixed_score_measured_ref {p : ℕ} [NeZero p] (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p)
    (hF : (cbWardFull c x hx U z).PosSemidef) (hf : (cbWardFull c x hx U z).trace = 1)
    (hd : (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z).trace = 0)
    (hk : 2 < cbWardRows c x) :
    CbMixedScalarSite c x hx H U B h z 0 (cbMixedScalarMoment (p * cbWardRows c x) / cbWardRows c x) := by
  let j := h ⟨x, hm⟩
  let F := cbWardFull c x hx U z
  let D := cbWardActive c x hx H U h z - cbWardActive c x hx H B h z
  refine cbMixed_score_site c x hx H U B h z (checkerboardSliceSample c x hx j)
    (fun u ↦ gaussianProbeTrace F (checkerboardFullSample c x hx u))
    (cbMixed_trace_slice c x hx H U hm hu h z) (cbMixed_trace_slice c x hx H B hm hb h z)
    (cbMixed_full_denominator c x hx H U hu h z) ?_
  obtain ⟨R, hr, hs, he⟩ := cbCurve_site_blocks c x hx H U hm hu h z
  simp only [cbCurveRead, cbCurve_probe, Matrix.transpose_transpose] at he
  dsimp only [j, F]
  simp only [hs, he]
  exact cbCurve_pull_mean hr (f := fun a ↦
    gaussianProbeTrace D (closedRowBlock j a) ^ 2 / closedTracedProbe F a ^ 2)
    (cbMixed_scalar_blocks hk j hd hF hf)

theorem cbMixed_score_unmeasured_ref {p : ℕ} [NeZero p] (hm : x ∉ H) (hu : x ∈ U) (hb : x ∈ B)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p)
    (hF : (cbWardFull c x hx U z).PosSemidef) (hf : (cbWardFull c x hx U z).trace = 1)
    (hd : (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z).trace = 0)
    (hk : 2 < ((p * 6 ^ (c.profile x).2) * 6 ^ (c.profile x).1)) :
    let k := ((p * 6 ^ (c.profile x).2) * 6 ^ (c.profile x).1)
    CbMixedScalarSite c x hx H U B h z 0 (cbMixedScalarMoment k / k) := by
  intro k
  let F := cbWardFull c x hx U z
  let D := cbWardActive c x hx H U h z - cbWardActive c x hx H B h z
  refine cbMixed_score_site c x hx H U B h z (checkerboardFullSample c x hx)
    (fun u ↦ gaussianProbeTrace F (checkerboardFullSample c x hx u))
    (cbMixed_trace_full c x hx H U hm hu h z) (cbMixed_trace_full c x hx H B hm hb h z)
    (cbMixed_full_denominator c x hx H U hu h z) ?_
  exact cbCurve_pull_mean (checkerboardFullSample_measurePreserving (D := 6) (p := p) c x hx)
    (f := fun a ↦ gaussianProbeTrace D a ^ 2 / gaussianProbeTrace F a ^ 2)
    (cbMixed_scalar_same hk hd hF hf)

theorem cbMixed_score_weaken {p : ℕ} {h : H → Fin p} {z : gaussianGraphSamples G 6 p}
    {θ : ℝ} {a b j k : ℕ} (hk : 2 < k) (hj : k ≤ j) (hb : 0 < b) (ha : b ≤ a)
    (hs : CbMixedScalarSite c x hx H U B h z θ (cbMixedScalarMoment j / a)) :
    CbMixedScalarSite c x hx H U B h z θ (cbMixedScalarMoment k / b) := by
  refine ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by norm_num)) (cbWard_input_nonneg c x hx H U B false h z))⟩
  exact div_le_div₀ (by unfold cbMixedScalarMoment inverseSecond; positivity) (cbMixed_moment_le hk hj)
    (by positivity) (by exact_mod_cast ha)

theorem cbMixed_score_ae {p : ℕ} (hp : 1 < p) (ho : 0 < (c.profile x).1) (hu : x ∈ U) (hb : x ∈ B)
    (h : H → Fin p) :
    let m := decide (x ∈ H)
    let o := (c.profile x).1
    let t := (c.profile x).2
    let k := rows m o t
    ∀ᵐ z ∂gaussianGraphLaw G 6 p,
      CbMixedScalarSite c x hx H U B h z 1 (cbMixedScalarMoment k / k) ∧
      CbMixedScalarSite c x hx H U B h z 0 (cbMixedScalarMoment (rows false o t) / k) := by
  intro m o t k
  let _ : NeZero p := ⟨by omega⟩
  filter_upwards [cbWard_inputs_ae_rows hp c x hx H U h, cbWard_inputs_ae_rows hp c x hx H B h] with z hz hy
  have hd : (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z).trace = 0 := by
    rw [Matrix.trace_sub, hz.2.2.1, hy.2.2.1, sub_self]
  by_cases hm : x ∈ H
  · have hr := cbCurve_row_size true ho t
    have h1 : cbCurveBath true t * 6 ^ o = cbWardRows c x := by
      simp [cbCurveBath, physicalRows, cbWardRows, t, o]
    have hk : 2 < cbWardRows c x := (by decide : 2 < 4).trans (hr.1.trans_eq h1)
    have he : k = cbWardRows c x := by
      unfold k m
      rw [decide_eq_true hm]
      exact hr.2.symm.trans h1
    have h0 : rows false o t = 2 * cbWardRows c x := by
      rw [← (cbCurve_row_size false ho t).2]
      exact mul_assoc 2 (6 ^ t) (6 ^ o)
    rw [he, h0]
    have hlarge : 2 * cbWardRows c x ≤ p * cbWardRows c x := Nat.mul_le_mul_right _ hp
    exact ⟨cbMixed_score_retained c x hx H U B h z hk
      (checkerboardSliceSample_measurePreserving (D := 6) c x hx (h ⟨x, hm⟩))
      (cbMixed_trace_slice c x hx H U hm hu h z) (cbMixed_trace_slice c x hx H B hm hb h z)
      hz.1 hz.2.2.1 hd,
      cbMixed_score_weaken c x hx H U B (by omega) hlarge (by omega) le_rfl
        (cbMixed_score_measured_ref c x hx H U B hm hu hb h z hz.2.1 hz.2.2.2 hd hk)⟩
  have hr := cbCurve_row_size false ho t
  have hk : 2 < (2 * 6 ^ t) * 6 ^ o := (by decide : 2 < 4).trans hr.1
  have he : k = rows false o t := by simp only [k, m, decide_eq_false hm]
  have hlarge : 2 * 6 ^ t * 6 ^ o ≤ p * 6 ^ t * 6 ^ o := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  rw [he, ← hr.2]
  constructor <;> apply cbMixed_score_weaken c x hx H U B hk hlarge (by omega) hlarge
  · exact cbMixed_score_retained c x hx H U B h z (hk.trans_le hlarge)
      (checkerboardFullSample_measurePreserving (D := 6) (p := p) c x hx)
      (cbMixed_trace_full c x hx H U hm hu h z) (cbMixed_trace_full c x hx H B hm hb h z)
      hz.1 hz.2.2.1 hd
  exact cbMixed_score_unmeasured_ref c x hx H U B hm hu hb h z hz.2.1 hz.2.2.2 hd (hk.trans_le hlarge)

theorem cbMixed_integrate_root {p : ℕ} (hp : 1 < p) (keep : Bool) (h : H → Fin p)
    (q : gaussianGraphSamples G 6 p → ℝ) (hq : Measurable q ∧ ∀ z, 0 ≤ q z) {C : ℝ}
    (hs : ∀ᵐ z ∂gaussianGraphLaw G 6 p,
      Integrable (fun u ↦ q (cbWardReplace x z u)) (gaussianGraphSiteLaw G 6 p x) ∧
      cbWardRootMean x q z ≤ C * checkerboardInputScore c x hx H U B keep h z) :
    let μ := gaussianGraphLaw G 6 p
    Integrable q μ ∧ (∫ z, q z ∂μ) ≤ C * ∫ z, checkerboardInputScore c x hx H U B keep h z ∂μ := by
  intro μ
  let _ : NeZero p := ⟨by omega⟩
  let ν := gaussianGraphSiteLaw G 6 p x
  let r := fun p : gaussianGraphSamples G 6 p × gaussianGraphSiteSample G 6 p x ↦
    cbWardReplace x p.1 p.2
  have hr : MeasurePreserving r (μ.prod ν) μ := cbWard_replace_preserving G x p
  obtain ⟨hf, hn⟩ := hq
  have hw := (checkerboard_input_weighted (D := 6) hp
    c x hx H U B keep h).1.const_mul C
  obtain ⟨hint, hle⟩ := integral_fresh_site_bound μ ν (hf.comp hr.measurable).aestronglyMeasurable
    (fun p ↦ hn (r p)) hw hs
  have he := integral_map hr.measurable.aemeasurable (hf.aestronglyMeasurable (μ := Measure.map r (μ.prod ν)))
  rw [hr.map_eq] at he
  rw [integral_const_mul] at hle
  exact ⟨(hr.integrable_comp hf.aestronglyMeasurable).mp hint, he.trans_le hle⟩

theorem cbMixed_probe_of_site {p : ℕ} (hp : 1 < p) (hu : x ∈ U) (hb : x ∈ B) {θ C : ℝ}
    (hs : ∀ h, ∀ᵐ z ∂gaussianGraphLaw G 6 p, CbMixedScalarSite c x hx H U B h z θ C) :
    CbMixedScalarProbe c x hx H U B p θ C := by
  intro h
  exact cbMixed_integrate_root c x hx H U B hp false h _ (cbWard_scalar_score c x hx H U B hu hb θ h)
    (C := 6 * C) (hs h)

/-- The scalar square of fd:eq:checker6AB for every ordinary profile.
The root and all spectators are on the same cut in both networks. -/
theorem cbMixed_scalar_rows {r : ℕ} (hr : 1 < r) (black : V → Bool) (hsel : x ∈ c.selectedEndpoints)
    (hH : ∀ v ∈ H, black v = true) (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    checkerboardLocalMean 6 c x hx H U B r cbScalar ≤
      checkerboardScalarRate (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 *
        (cbWardSpectatorFactor c black x * checkerboardInputMean 6 c x hx H U B r false) := by
  have hs := cbMixed_score_ae c x hx H U B hr (c.selectedEndpoints_profile_pos x hsel) (hU hsel) (hB hsel)
  exact cbMixed_scalar_of_probes c x hx H U B hr black hsel hH hU hB hne
    (cbMixed_probe_of_site c x hx H U B hr (hU hsel) (hB hsel) fun h ↦ (hs h).mono fun _ hz ↦ hz.1)
    (cbMixed_probe_of_site c x hx H U B hr (hU hsel) (hB hsel) fun h ↦ (hs h).mono fun _ hz ↦ hz.2)

theorem cbMixed_scalar (black : V → Bool) (hsel : x ∈ c.selectedEndpoints)
    (hH : ∀ v ∈ H, black v = true) (hU : c.selectedEndpoints ⊆ U) (hB : c.selectedEndpoints ⊆ B)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) :
    checkerboardLocalMean 6 c x hx H U B 2 cbScalar ≤
      checkerboardScalarRate (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 *
        checkerboardScalarInput c black x hx H U B := by
  exact cbMixed_scalar_rows c x hx H U B (by decide : 1 < 2) black hsel hH hU hB hne

end PEPSProofs.ReadoutBorn
