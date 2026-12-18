import PEPSProofs.CheckerboardCurveSite

/-! Ordinary empty-spectator curvature on the original cut, fd:eq:checker6emptysite. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive (Cut indexedObservable)
open FrontierTracelessBasis (numberedObservable Direction)
open CheckerboardStar (spectators)

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : Cut G) (x : V) (hx : x ∉ c.removed) (H U B : Finset V)

open CheckerboardStar (physicalRows)

theorem cbCurve_measured_site {p : ℕ} (hp₂ : 2 ≤ p) (ho : 0 < (c.profile x).1)
    (ht' : ¬ ((c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) (hm : x ∈ H) (hu : x ∈ U)
    (h : H → Fin p) (z : gaussianGraphSamples G 6 p)
    (S D : Matrix (cbWardFresh c x) (cbWardFresh c x) ℂ)
    (hF : (cbWardFull c x hx U z)ᵀ.PosSemidef) (hf : (cbWardFull c x hx U z)ᵀ.trace = 1)
    (hS : S.PosSemidef) (ht : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let ν := gaussianGraphSiteLaw G 6 p x
    let j := h ⟨x, hm⟩
    let f := fun a ↦ cbCurveFine (6 ^ (c.profile x).2) (c.profile x).1 S D
      (checkerboardSliceSample c x hx j a) /
      cbCurveRead (cbWardFull c x hx U z)ᵀ (checkerboardFullSample c x hx a)
    Integrable f ν ∧ (∫ a, f a ∂ν) ≤
      (checkerboardCurvature true (c.profile x).1 (c.profile x).2 : ℝ) * ‖D‖ ^ 2 := by
  let _ : NeZero p := ⟨by omega⟩
  intro ν j f
  obtain ⟨R, hR, hslice, he⟩ := cbCurve_site_blocks c x hx H U hm hu h z
  have hp := cbCurve_measured hp₂ j ho ht' hF hf hS ht hD hd
  dsimp only at hp
  rw [show cbCurveBath true (c.profile x).2 = 6 ^ (c.profile x).2 from
    Nat.one_mul _, Matrix.transpose_transpose] at hp
  unfold f j
  simp only [hslice, he]
  exact cbCurve_pull_mean hR (f := fun g ↦ cbCurveFine (6 ^ (c.profile x).2) (c.profile x).1
    S D (closedRowBlock j g) / closedTracedProbe (cbWardFull c x hx U z) g) hp

theorem cbCurve_full_site {p : ℕ} (hp : 2 ≤ p) (ho : 0 < (c.profile x).1) (z : gaussianGraphSamples G 6 p)
    (S D : Matrix (cbWardFresh c x) (cbWardFresh c x) ℂ)
    (hF : (cbWardFull c x hx U z)ᵀ.PosSemidef) (hf : (cbWardFull c x hx U z)ᵀ.trace = 1)
    (hS : S.PosSemidef) (ht : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let ν := gaussianGraphSiteLaw G 6 p x
    let a := p * 6 ^ (c.profile x).2
    let f := fun u ↦ cbCurveFine a (c.profile x).1 S D (checkerboardFullSample c x hx u) /
      cbCurveRead (cbWardFull c x hx U z)ᵀ (checkerboardFullSample c x hx u)
    Integrable f ν ∧ (∫ u, f u ∂ν) ≤
      (checkerboardCurvature false (c.profile x).1 (c.profile x).2 : ℝ) * ‖D‖ ^ 2 := by
  intro ν a f
  exact cbCurve_pull_mean (checkerboardFullSample_measurePreserving (D := 6) (p := p) c x hx)
    (f := fun g ↦ cbCurveFine a (c.profile x).1 S D g / cbCurveRead (cbWardFull c x hx U z)ᵀ g)
    (cbCurve_unmeasured hp ho _ hF hf hS ht hD hd)

theorem cbCurve_site_average {d p : ℕ} [NeZero d] [NeZero p] (hs : spectators c x = ∅) (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) (z : gaussianGraphSamples G d p)
    {a : ℕ} (g : gaussianGraphSiteSample G d p x →
      Sample (Fin (a * d ^ (c.profile x).1) × cbWardFresh c x d)) {C : ℝ}
    (hU : ∀ u, cbCurveRootEndpoint c x hx H U h (cbWardReplace x z u) a (g u))
    (hB : ∀ u, cbCurveRootEndpoint c x hx H B h (cbWardReplace x z u) a (g u)) :
    let ν := gaussianGraphSiteLaw G d p x
    let S := (cbCurvePath c x hx H U B s h z)ᵀ
    let D := (cbWardActive c x hx H U h z - cbWardActive c x hx H B h z)ᵀ
    let r := fun u ↦ cbCurveRead (cbWardFull c x hx U z)ᵀ (checkerboardFullSample c x hx u)
    let score := fun u ↦ cbCurveFine a (c.profile x).1 S D (g u) / r u
    (∀ W : unitaryGroup (Fin (a * d ^ (c.profile x).1)) ℂ,
      ∃ R, MeasurePreserving R ν ν ∧ ∀ u, r (R u) = r u ∧
        ∀ A, deletionRowOutput A (g (R u)) = W.valᴴ * deletionRowOutput A (g u) * W.val) →
    (Integrable score ν ∧ (∫ u, score u ∂ν) ≤ C * ‖D‖ ^ 2) →
      Integrable (fun u ↦ cbCurveHalf c x hx H U B s h (cbWardReplace x z u)) ν ∧
      cbWardRootMean x (cbCurveHalf c x hx H U B s h) z ≤
        C * checkerboardInputScore c x hx H U B false h z := by
  intro ν S D r score hrot hp
  have hw := bornTiltWeight_nonneg (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  have hm : Measurable (fun u : gaussianGraphSiteSample G d p x ↦ cbWardReplace x z u) :=
    Measurable.of_uncurry_left (f := cbWardReplace (G := G) x) (cbWard_replace_preserving G x p d).measurable
  rw [← cbCurve_input_size c x hx H U B, mul_left_comm C]
  refine cbCurve_test_mean (μ := ν) (a := a) (o := (c.profile x).1) S D g r
    (fun u ↦ cbCurveHalf c x hx H U B s h (cbWardReplace x z u)) hw
    ((measurable_cbCurveHalf c x hx H U B hu hb s h).comp hm)
    (fun u ↦ cbCurve_half_nonneg c x hx H U B hu hb hi h _) ?_ hrot hp.1 hp.2
  intro u
  rw [cbCurve_site_score c x hx H U B hs s h z u (hU u) (hB u),
    cbCurve_site_reference c x hx U hu]

/-- Both branches use the full sample in the denominator. The retained
sample in the numerator may be a single physical block. -/
def cbCurveSiteEstimate {d p a : ℕ} [NeZero d]
    (g : gaussianGraphSiteSample G d p x →
      Sample (Fin (a * d ^ (c.profile x).1) × cbWardFresh c x d)) (C : ℝ) : Prop :=
  ∀ (z : gaussianGraphSamples G d p) (S Δ : Matrix (cbWardFresh c x d) (cbWardFresh c x d) ℂ),
    (cbWardFull c x hx U z)ᵀ.PosSemidef → (cbWardFull c x hx U z)ᵀ.trace = 1 →
    S.PosSemidef → S.trace = 1 → Δ.IsHermitian → Δ.trace = 0 →
    let ν := gaussianGraphSiteLaw G d p x
    let f := fun u ↦ cbCurveFine a (c.profile x).1 S Δ (g u) /
      cbCurveRead (cbWardFull c x hx U z)ᵀ (checkerboardFullSample c x hx u)
    Integrable f ν ∧ (∫ u, f u ∂ν) ≤ C * ‖Δ‖ ^ 2

def cbCurveSiteBounds (d : ℕ) {p : ℕ} [NeZero d] (h : H → Fin p) (C : ℝ) : Prop :=
  (∀ hm : x ∈ H, cbCurveSiteEstimate c x hx U (d := d) (a := d ^ (c.profile x).2)
    (checkerboardSliceSample c x hx (h ⟨x, hm⟩)) C) ∧
  (x ∉ H → cbCurveSiteEstimate c x hx U (d := d) (p := p) (a := p * d ^ (c.profile x).2)
    (checkerboardFullSample c x hx) C)

theorem cbCurve_ordinary_resample {d p : ℕ} [NeZero d] (hp : 2 ≤ p)
    (hs : spectators c x = ∅) (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) {C : ℝ}
    (hprice : cbCurveSiteBounds c x hx H U d h C) :
    ∀ᵐ z ∂gaussianGraphLaw G d p,
      Integrable (fun u ↦ cbCurveHalf c x hx H U B s h (cbWardReplace x z u))
        (gaussianGraphSiteLaw G d p x) ∧
      cbWardRootMean x (cbCurveHalf c x hx H U B s h) z ≤
        C * checkerboardInputScore c x hx H U B false h z := by
  let _ : NeZero p := ⟨by omega⟩
  filter_upwards [cbWard_inputs_ae_rows hp c x hx H U h, cbWard_inputs_ae_rows hp c x hx H B h] with z hz hy
  obtain ⟨hS, ht, hD, hd⟩ := cbCurve_density_pair hz.1 hy.1 hz.2.2.1 hy.2.2.1 hi
  have hF := hz.2.1.transpose
  have hf : (cbWardFull c x hx U z)ᵀ.trace = 1 := (Matrix.trace_transpose _).trans hz.2.2.2
  by_cases hm : x ∈ H
  · let j := h ⟨x, hm⟩
    refine cbCurve_site_average c x hx H U B hs hu hb hi h z (a := d ^ (c.profile x).2)
      (checkerboardSliceSample c x hx j) ?_ ?_
      (cbCurve_site_slice_rotation c x hx z j _) ?_
    · intro u
      simpa only [cbWard_replace_root] using
        cbCurve_slice_endpoint c x hx H U hs hm hu h (cbWardReplace x z u)
    · intro u
      simpa only [cbWard_replace_root] using
        cbCurve_slice_endpoint c x hx H B hs hm hb h (cbWardReplace x z u)
    exact hprice.1 hm z _ _ hF hf hS ht hD hd
  refine cbCurve_site_average c x hx H U B hs hu hb hi h z (a := p * d ^ (c.profile x).2)
    (checkerboardFullSample c x hx) ?_ ?_ (cbCurve_site_full_rotation c x hx _) ?_
  · intro u
    simpa only [cbWard_replace_root] using
      cbCurve_full_endpoint c x hx H U hs hm hu h (cbWardReplace x z u)
  · intro u
    simpa only [cbWard_replace_root] using
      cbCurve_full_endpoint c x hx H B hs hm hb h (cbWardReplace x z u)
  exact hprice.2 hm z _ _ hF hf hS ht hD hd

theorem cbCurve_ordinary_bound {d p : ℕ} [NeZero d] (hp : 2 ≤ p)
    (hs : spectators c x = ∅) (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) {C : ℝ}
    (hprice : cbCurveSiteBounds c x hx H U d h C) :
    let μ := gaussianGraphLaw G d p
    let f := cbCurveHalf (D := d) c x hx H U B s h
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤
      C *
        ∫ z, checkerboardInputScore c x hx H U B false h z ∂μ := by
  let _ : NeZero p := ⟨by omega⟩
  intro μ f
  let ν := gaussianGraphSiteLaw G d p x
  let r := fun y : gaussianGraphSamples G d p × gaussianGraphSiteSample G d p x ↦
    cbWardReplace x y.1 y.2
  have hr : MeasurePreserving r (μ.prod ν) μ := cbWard_replace_preserving G x p d
  have hf : Measurable f := measurable_cbCurveHalf c x hx H U B hu hb s h
  have hw := (checkerboard_input_weighted (D := d) hp c x hx H U B false h).1.const_mul C
  obtain ⟨hint, hle⟩ := integral_fresh_site_bound μ ν (hf.comp hr.measurable).aestronglyMeasurable
    (fun p ↦ cbCurve_half_nonneg c x hx H U B hu hb hi h (r p))
    hw (cbCurve_ordinary_resample c x hx H U B hp hs hu hb hi h hprice)
  have he := integral_map hr.measurable.aemeasurable (hf.aestronglyMeasurable (μ := Measure.map r (μ.prod ν)))
  rw [hr.map_eq] at he
  rw [integral_const_mul] at hle
  exact ⟨(hr.integrable_comp hf.aestronglyMeasurable).mp hint, he.trans_le hle⟩

theorem cbCurve_ordinary_rows {p : ℕ} (hp : 2 ≤ p)
    (hs : spectators c x = ∅) (ho : 0 < (c.profile x).1)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) (hu : x ∈ U) (hb : x ∈ B) :
    checkerboardLocalMean 6 c x hx H U B p cbTotal ≤
      (checkerboardCurvature (decide (x ∈ H)) (c.profile x).1 (c.profile x).2 : ℝ) *
        checkerboardInputMean 6 c x hx H U B p false := by
  refine cbCurve_local_of_bound_rows c x hx H U B hp hu hb ?_
  intro s hi
  unfold cbWardMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ (cbCurve_ordinary_bound c x hx H U B hp hs hu hb hi h ?_).2
  constructor
  · intro hm
    rw [decide_eq_true hm]
    exact cbCurve_measured_site c x hx H U hp ho (fun h' ↦ hne ⟨hm, h'⟩) hm hu h
  intro hm
  rw [decide_eq_false hm]
  exact cbCurve_full_site c x hx U hp ho

theorem cbCurve_ordinary_curvature (hs : spectators c x = ∅) (ho : 0 < (c.profile x).1)
    (hne : ¬ (x ∈ H ∧ (c.profile x).1 = 1 ∧ (c.profile x).2 = 0)) (hu : x ∈ U) (hb : x ∈ B) :
    CheckerboardCurvatureMoment c x hx H U B := by
  exact cbCurve_ordinary_rows c x hx H U B le_rfl hs ho hne hu hb

end PEPSProofs.ReadoutBorn
