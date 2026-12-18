import PEPSProofs.CheckerboardCurveRoot
import PEPSProofs.CheckerboardCurveSelection

/-! A measured six-row singleton with no spectators. Use the higher-p
Ward moments on the original coupled inputs, integrating the selected
row block against the full reference at each interpolation parameter. -/

open Matrix MeasureTheory QICLean.ComplexGaussian Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar (spectators)
open FrontierFive (Cut)
open TNLean.PEPS (TorusVertex torusGraph)

variable {p : ℕ}

theorem HigherWard.reference_price [NeZero p] {I : Type*} [Fintype I] [DecidableEq I]
    (hp : 2 ≤ p) (s : Fin p) {F S D : Matrix I I ℂ}
    (hF : F.PosSemidef) (hf : F.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    let μ := law (Fin p × (Fin 6 × I))
    let g := fun a ↦ cbCurveRows S D (closedRowBlock s a) / cbWardRay 0 F F 0 a
    Integrable g μ ∧ (∫ a, g a ∂μ) ≤ cbCurveSeries (‖S‖ ^ 2) (‖F‖ ^ 2) * ‖D‖ ^ 2 := by
  have he (a : Sample (Fin p × (Fin 6 × I))) : cbWardRay 0 F F 0 a = closedTracedProbe F a := by
    rw [closedTracedProbe_eq_closedWeightedProbe]
    simp only [cbWardRay, checkerboardRootRayBlocks, sub_zero, zero_smul, add_zero, ite_self,
      one_mul, closedWeightedProbe, gaussianProbeTrace, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul]
  have h := block_price hp s hF.transpose ((Matrix.trace_transpose F).trans hf) hS hs hD hd
  simpa only [he, Matrix.transpose_transpose, Matrix.frobenius_norm_transpose] using h

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem HigherWard.resample_curve (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (H U B : Finset V) (hp : 2 ≤ p) (hs : spectators c x = ∅) (ho : (c.profile x).1 = 1)
    (ht : (c.profile x).2 = 0) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin p) :
    ∀ᵐ z ∂gaussianGraphLaw G 6 p,
      Integrable (fun a ↦ cbCurveHalf c x hx H U B s h (cbWardReplace x z a))
        (gaussianGraphSiteLaw G 6 p x) ∧
      cbWardRootMean x (cbCurveHalf c x hx H U B s h) z ≤
      cbCurveSeries (‖cbCurvePath c x hx H U B s h z‖ ^ 2) (‖cbWardFull c x hx U z‖ ^ 2) *
        checkerboardInputScore c x hx H U B false h z := by
  let _ : NeZero p := ⟨by omega⟩
  filter_upwards [cbWard_inputs_ae_rows hp c x hx H U h, cbWard_inputs_ae_rows hp c x hx H B h] with z hz hy
  have hk : cbWardRows c x = 6 := by simp [cbWardRows, ho, ht]
  obtain ⟨hS, hT, hD, hd⟩ := cbCurve_density_pair hz.1 hy.1 hz.2.2.1 hy.2.2.1 hi
  obtain ⟨R, hR, he⟩ := cbCurve_site_rows c x hx H U B hs ho ht hm hu hb hi h z
  have hw := bornTiltWeight_nonneg (gaussianGraphRows z) H (U \ (c.fullDeletion x).removed) h
  have hm' : Measurable (fun a : gaussianGraphSiteSample G 6 p x ↦ cbWardReplace x z a) :=
    Measurable.of_uncurry_left (f := cbWardReplace (G := G) x) (cbWard_replace_preserving G x p).measurable
  have hh := cbCurve_pull_of_price hk (h ⟨x, hm⟩)
    (reference_price hp _ hz.2.1 hz.2.2.2 hS hT hD hd) hw R hR
    (fun a ↦ cbCurveHalf c x hx H U B s h (cbWardReplace x z a))
    ((measurable_cbCurveHalf c x hx H U B hu hb s h).comp hm') he
  rw [Matrix.frobenius_norm_transpose] at hh
  rw [← cbCurve_input_size c x hx H U B, cbCurvePath]
  exact hh

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

/-- Total measured square at a singleton on the original torus.
Both comparison regions use the same tensor draw and the same history.
There is no hypothesis on a price, a moment or a spectral integral. -/
theorem HigherWard.measured_singleton (c : Cut (TG)) (x : TV) (hx : x ∉ c.removed)
    (H U B : Finset TV) (hp : 3 ≤ p) (hs : spectators c x = ∅) (ho : (c.profile x).1 = 1)
    (ht : (c.profile x).2 = 0) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) :
    checkerboardLocalMean 6 c x hx H U B p cbTotal ≤
      79 / 72 * checkerboardInputMean 6 c x hx H U B p false := by
  have hp' : 1 < p := by omega
  refine cbCurve_local_of_bound_rows c x hx H U B hp' hu hb ?_
  intro s hi
  have hw := graph_curve c x hx H U B hp false hi h3 hU hB hH
  refine le_trans (Finset.sum_le_sum ?_) hw.bound
  intro h _
  let μ := gaussianGraphLaw (TG) 6 p
  let ν := gaussianGraphSiteLaw (TG) 6 p x
  let f := cbCurveHalf (D := 6) c x hx H U B s h
  let r := fun y : gaussianGraphSamples (TG) 6 p × gaussianGraphSiteSample (TG) 6 p x ↦
    cbWardReplace x y.1 y.2
  have hr : MeasurePreserving r (μ.prod ν) μ := cbWard_replace_preserving (TG) x p
  have hf : Measurable f := measurable_cbCurveHalf c x hx H U B hu hb s h
  have hl := (integral_fresh_site_bound μ ν (hf.comp hr.measurable).aestronglyMeasurable
    (fun y ↦ (cbCurve_half_rows c x hx H U B hs ho ht hm hu hb hi h (r y)).1)
    (hw.integrable h) (resample_curve c x hx H U B hp' hs ho ht hm hu hb hi h)).2
  have he := integral_map hr.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map r (μ.prod ν)))
  rw [hr.map_eq] at he
  exact he.trans_le hl

end PEPSProofs.ReadoutBorn
