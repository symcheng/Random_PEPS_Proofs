import PEPSProofs.CheckerboardCurveRoot
import PEPSProofs.CheckerboardCurveCost

/-! From the one-block row inequality to the original torus cut.
Integrability is proved before integrating the resampled root. -/

open Matrix MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar (spectators)
open TNLean.PEPS (TorusVertex torusGraph)
open FrontierFive (Cut)

variable {L : ℕ} [NeZero L] [Fact (1 < L)]
local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable (c : Cut (torusGraph L L)) (x : TorusVertex L L) (hx : x ∉ c.removed)
  (H U B : Finset (TorusVertex L L))

theorem cbCurve_price_integrable (h3 : (c.freshNeighbors x).card = 3)
    (hU : c.freshNeighbors x ⊆ U) (hB : c.freshNeighbors x ⊆ B)
    (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H) {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1)
    (h : H → Fin 2) :
    Integrable (fun z ↦ cbCurveLocalCost c x hx H U B s h z *
      checkerboardInputScore c x hx H U B false h z) (gaussianGraphLaw (TG) 6 2) := by
  have hF : Measurable (cbWardFull (D := 6) (p := 2) c x hx U) := measurable_cbWardInput c x hx U
  have hp (z) : (cbWardFull (D := 6) (p := 2) c x hx U z).PosSemidef :=
    checkerboardRootInputCoefficient_posSemidef c x hx _
      ((c.fullDeletion x).cutState_posSemidef (gaussianGraphRows z) U)
  have hm : Measurable (cbCurveLocalCost c x hx H U B s h) :=
    measurable_cbCurveCost hF hp (measurable_cbWardNorm (measurable_cbCurvePath c x hx H U B s h))
  have hw := (checkerboard_input_weighted (D := 6) (by decide : 1 < 2) c x hx H U B false h).1
  have hc := cbCurve_graph_bound c x hx H U B hi h3 hU hB hH
  refine (hc.integrable h).mono' (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards [cbCurve_local_cost c x hx H U B s h] with z hz
  have hn := cbWard_input_nonneg c x hx H U B false h z
  exact (Real.norm_of_nonneg (mul_nonneg hz.1 hn)).le.trans (mul_le_mul_of_nonneg_right hz.2 hn)

theorem cbCurve_site_bound (hs : spectators c x = ∅) (ho : (c.profile x).1 = 1)
    (ht : (c.profile x).2 = 0) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H)
    (hrow : CheckerboardCurveTraceOne (cbWardFresh c x) 6)
    {s : ℝ} (hi : s ∈ Set.Icc (0 : ℝ) 1) (h : H → Fin 2) :
    let μ := gaussianGraphLaw (TG) 6 2
    let f := cbCurveHalf (D := 6) c x hx H U B s h
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤
      ∫ z, cbCurveLocalCost c x hx H U B s h z * checkerboardInputScore c x hx H U B false h z ∂μ := by
  intro μ f
  let ν := gaussianGraphSiteLaw (TG) 6 2 x
  let r := fun p : gaussianGraphSamples (TG) 6 2 × gaussianGraphSiteSample (TG) 6 2 x ↦
    cbWardReplace x p.1 p.2
  have hr : MeasurePreserving r (μ.prod ν) μ := cbWard_replace_preserving (TG) x
  have hf : Measurable f := measurable_cbCurveHalf c x hx H U B hu hb s h
  have hw := cbCurve_price_integrable c x hx H U B h3 hU hB hH hi h
  obtain ⟨hint, hle⟩ := integral_fresh_site_bound μ ν (hf.comp hr.measurable).aestronglyMeasurable
    (fun p ↦ (cbCurve_half_rows c x hx H U B hs ho ht hm hu hb hi h (r p)).1)
    hw (cbCurve_resample c x hx H U B hs ho ht hm hu hb hi h hrow)
  have he := integral_map hr.measurable.aemeasurable (hf.aestronglyMeasurable (μ := Measure.map r (μ.prod ν)))
  rw [hr.map_eq] at he
  exact ⟨(hr.integrable_comp hf.aestronglyMeasurable).mp hint, he.trans_le hle⟩

theorem cbCurve_slices_of_trace_one (hs : spectators c x = ∅) (ho : (c.profile x).1 = 1)
    (ht : (c.profile x).2 = 0) (hm : x ∈ H) (hu : x ∈ U) (hb : x ∈ B)
    (h3 : (c.freshNeighbors x).card = 3) (hU : c.freshNeighbors x ⊆ U)
    (hB : c.freshNeighbors x ⊆ B) (hH : ∀ v ∈ c.freshNeighbors x, v ∉ H)
    (hrow : CheckerboardCurveTraceOne (cbWardFresh c x) 6) :
    CheckerboardCurveSlices c x hx H U B := by
  intro s hi
  exact Finset.sum_le_sum fun h _ ↦
    (cbCurve_site_bound c x hx H U B hs ho ht hm hu hb h3 hU hB hH hrow hi h).2

end PEPSProofs.ReadoutBorn
