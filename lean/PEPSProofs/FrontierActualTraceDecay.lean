import PEPSProofs.FrontierActualReadout

/-! The four-leg trace-decay theorem for the actual Gaussian cavity. -/

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

namespace PEPSProofs.FrontierFive

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

/-- The four-leg theorem applied to the Gaussian cavity on the original
sample law. Its sector inputs are the local inequalities and integrability
of the actual cut error moments. -/
theorem mean_trace_decay_actual_of_local_sector_bounds (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (w v : V) (order : Fin 4 ≃ G.neighborFinset v) (U U' : Finset V) (hv : v ∉ U) (hv' : v ∉ U')
    (t : ℕ) (hFar : t + 1 ≤ G.dist w v)
    (hInt : ∀ c : Cut G, Integrable
      (fun x : gaussianGraphSamples G 5 p => c.observedErrorAt (gaussianGraphRows x) U U') (gaussianGraphLaw G 5 p))
    (hlocal : Cut.LocalSectorBounds w (fun c : Cut G => ∫ x,
      c.observedErrorAt (gaussianGraphRows x) U U' ∂gaussianGraphLaw G 5 p)) :
    (∫ x : gaussianGraphSamples G 5 p, Matrix.traceNorm
      (gaussianGraphCavityState (gaussianGraphRows x) U' v - gaussianGraphCavityState (gaussianGraphRows x) U v)
        ∂gaussianGraphLaw G 5 p) ≤ 50 * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) := by
  let μ := gaussianGraphLaw G 5 p
  let Δ := fun x : gaussianGraphSamples G 5 p =>
    orderedCavity v order (gaussianGraphRows x) U' - orderedCavity v order (gaussianGraphRows x) U
  have hMeas : Measurable Δ := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hEntry (W : Finset V) : Measurable (fun x : gaussianGraphSamples G 5 p =>
        orderedCavity v order (gaussianGraphRows x) W i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_orderedCavity v order W))
    exact (hEntry U').sub (hEntry U)
  have hΔ : AEStronglyMeasurable Δ μ := by
    let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 625) (Fin 625) ℂ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 625 → Fin 625 → ℂ))
    let _ : SecondCountableTopology (Matrix (Fin 625) (Fin 625) ℂ) :=
      inferInstanceAs (SecondCountableTopology (Fin 625 → Fin 625 → ℂ))
    exact hMeas.aestronglyMeasurable
  have hTrace : ∀ᵐ x ∂μ, (Δ x).trace = 0 := by
    filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) (D := 5) (by decide) hp] with x hx
    simp only [Δ, Matrix.trace_sub, orderedCavity_trace,
      activity_cavityState_trace_one _ U' v hv' (hx U').ne',
      activity_cavityState_trace_one _ U v hv (hx U).ne', sub_self]
  have hReindex : (∫ x, Matrix.traceNorm (Δ x) ∂μ) = _ :=
    integral_congr_ae (ae_of_all μ fun x => orderedCavity_traceNorm_sub v order (gaussianGraphRows x) U U')
  rw [← hReindex]
  refine mean_trace_decay_from_local_sector_bounds μ hdegree w v order _ hlocal Δ hΔ hTrace t hFar ?_ ?_
  · intro choose _
    exact (hInt (Cut.oneHoleSector v (selectedNeighbors v order choose))).congr
      (ae_of_all μ fun x => oneHole_observedErrorAt_eq_sector v order choose (gaussianGraphRows x) U U')
  · intro choose _
    exact oneHole_moment_compatibility μ v order choose gaussianGraphRows U U'

end PEPSProofs.FrontierFive
