import PEPSProofs.AmplitudeFinitePowersMeasurable
import PEPSProofs.FrontierCutLaw
import PEPSProofs.BornTiltExterior

/-! Original Gaussian law at physical dimension one, for arbitrary cuts and truncations. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open FrontierFive ReadoutBorn
open scoped Matrix ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D : ℕ}

/-- The empty sharp history gives positivity even at physical dimension one. -/
theorem gaussian_cut_nonzero (hD : D ≠ 0) :
    ∀ᵐ x ∂gaussianGraphLaw G D 1, ∀ (c : Cut G) (U : Finset V),
      (c.cutGram (gaussianGraphRows x) U).trace ≠ 0 := by
  filter_upwards [gaussianGraph_bornDefect_ae_pos (G := G) hD one_ne_zero ∅ (fun _ ↦ 0)]
    with x hx c U
  apply Cut.cutGram_trace_ne_zero_of_partialContraction_pos
  have hid : bornDefectRows (gaussianGraphRows x) ∅ (fun _ ↦ 0) = gaussianGraphRows x := by
    funext v a
    simp [bornDefectRows]
  rw [hid] at hx
  exact hx U

variable (c : Cut G) {U : Finset V}

def prefixError (U S : Finset V) (x : gaussianGraphSamples G D 1) : ℝ :=
  2 * Matrix.traceDistance (c.cutState (gaussianGraphRows x) U) (c.cutState (gaussianGraphRows x) S)

def prefixPurity (S : Finset V) (x : gaussianGraphSamples G D 1) : ℝ :=
  purity (c.cutState (gaussianGraphRows x) S)

theorem gaussian_prefix_estimate (hD : D ≠ 0) (hu : ∀ v : c.Remaining, v.val ∈ U)
    (S : Finset V) :
    TraceEstimate (gaussianGraphLaw G D 1) (prefixPurity c S) (prefixError c U S) := by
  refine prefix_estimate (c.measurable_gaussianCutState U) (c.measurable_gaussianCutState S)
    (fun x ↦ c.cutState_posSemidef _ _) (fun x ↦ c.cutState_posSemidef _ _) ?_
  filter_upwards [gaussian_cut_nonzero (G := G) hD] with x hx
  exact ⟨c.cutState_trace _ _ (hx c U), c.cutState_trace _ _ (hx c S),
    full_cut_projection c _ hu (hx c U)⟩

def splitError (U : Finset V) (x : gaussianGraphSamples G D 1) : ℝ :=
  letI : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  let ρ := splitState c (gaussianGraphRows x) U
  2 * Matrix.traceDistance ρ (independentMarginals ρ)

def selectedPurity (U : Finset V) (x : gaussianGraphSamples G D 1) : ℝ :=
  purity (c.selectedState (gaussianGraphRows x) U)

theorem gaussian_split_estimate (hD : D ≠ 0) (hu : ∀ v : c.Remaining, v.val ∈ U) :
    TraceEstimate (gaussianGraphLaw G D 1) (selectedPurity c U) (splitError c U) := by
  let : Fintype ((c.SelectedEdge → Fin D) × (c.TracedEdge → Fin D)) := instFintypeProd _ _
  have hmeas : Measurable (fun x : gaussianGraphSamples G D 1 ↦
      splitState c (gaussianGraphRows x) U) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact (measurable_pi_apply (c.splitBoundary.symm j)).comp
      ((measurable_pi_apply (c.splitBoundary.symm i)).comp (c.measurable_gaussianCutState U))
  refine split_estimate hmeas (fun x ↦ (c.cutState_posSemidef _ _).submatrix _) ?_
  filter_upwards [gaussian_cut_nonzero (G := G) hD] with x hx
  rw [Matrix.trace_submatrix_equiv, Matrix.submatrix_mul_equiv,
    c.cutState_trace _ _ (hx c U), full_cut_projection c _ hu (hx c U)]
  exact ⟨rfl, rfl⟩

end PEPSProofs.AmplitudeFinitePowers
