import PEPSProofs.FrontierActualTraceDecay
import PEPSProofs.FrontierCutLaw
import PEPSProofs.FrontierEnergyIntegral
import PEPSProofs.TorusGaussianPrefix

/-! Apply frontier induction to Gaussian cavity matrices once the four local
sector estimates are in hand. -/

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

namespace PEPSProofs.FrontierFive

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

noncomputable def Cut.gaussianErrorMean {D : ℕ} (c : Cut G) (U U' : Finset V) : ℝ :=
  ∫ x, c.observedErrorAt (gaussianGraphRows x) U U' ∂gaussianGraphLaw G D p

set_option maxHeartbeats 800000 in
theorem Cut.integrable_gaussianErrorAt {D : ℕ} [NeZero D] (hp : 1 < p) (c : Cut G) (U U' : Finset V) :
    Integrable (fun x ↦ c.observedErrorAt (gaussianGraphRows x) U U') (gaussianGraphLaw G D p) := by
  let ρ := fun x : gaussianGraphSamples G D p ↦ c.selectedState (gaussianGraphRows x) U
  let σ := fun x : gaussianGraphSamples G D p ↦ c.selectedState (gaussianGraphRows x) U'
  let F := fun X : Matrix (c.SelectedEdge → Fin D) (c.SelectedEdge → Fin D) ℂ ↦
    ∑ j, ‖(X * c.selectedProduct j).trace‖ ^ 2
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2
  have hmeas : Measurable (fun x ↦ σ x - ρ x) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have entry (S : Finset V) : Measurable (fun x : gaussianGraphSamples G D p ↦
        c.selectedState (gaussianGraphRows x) S i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (c.measurable_gaussianSelectedState (D := D) (p := p) S))
    exact (entry U').sub (entry U)
  have hpos (S : Finset V) : ∀ᵐ x ∂gaussianGraphLaw G D p,
      (c.selectedState (gaussianGraphRows x) S).PosSemidef ∧ (c.selectedState (gaussianGraphRows x) S).trace = 1 := by
    filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with x hx
    exact ⟨c.selectedState_posSemidef _ _, c.selectedState_trace _ _ (hx c S)⟩
  exact integrable_continuous_density_sub F hF ρ σ hmeas (hpos U) (hpos U')

private theorem matrix_eq_of_trace_eq_unique {ι : Type*} [Fintype ι] [Unique ι]
    {A B : Matrix ι ι ℂ} (h : A.trace = B.trace) : A = B := by
  classical
  ext i j
  rw [Unique.eq_default i, Unique.eq_default j]
  simpa only [Matrix.trace, Finset.univ_unique, Finset.sum_singleton, Matrix.diag_apply] using h

set_option maxHeartbeats 800000 in
/-- The empty sector is the trace, which cancels for the normalized states. -/
theorem Cut.gaussianErrorMean_empty {D : ℕ} [NeZero D] (hp : 1 < p) (c : Cut G) (U U' : Finset V)
    (h : c.selected = ∅) : c.gaussianErrorMean (D := D) (p := p) U U' = 0 := by
  let _ : IsEmpty c.SelectedEdge := ⟨fun i ↦ by
    have hi := i.property
    simp only [Cut.IsSelected, h, Finset.notMem_empty, or_self] at hi⟩
  have hz : ∀ᵐ x ∂gaussianGraphLaw G D p, c.observedErrorAt (gaussianGraphRows x) U U' = 0 := by
    filter_upwards [Cut.gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) hp] with x hx
    have hstate : c.selectedState (gaussianGraphRows x) U' = c.selectedState (gaussianGraphRows x) U :=
      matrix_eq_of_trace_eq_unique ((c.selectedState_trace _ _ (hx c U')).trans
        (c.selectedState_trace _ _ (hx c U)).symm)
    simp only [Cut.observedErrorAt, hstate, sub_self, Matrix.zero_mul, Matrix.trace_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  exact (integral_congr_ae hz).trans (integral_zero _ _)

noncomputable def Cut.observedErrorMean (c : Cut G) (U U' : Finset V) : ℝ :=
  c.gaussianErrorMean (D := 5) (p := p) U U'

theorem Cut.integrable_observedErrorAt (hp : 1 < p) (c : Cut G) (U U' : Finset V) :
    Integrable (fun x ↦ c.observedErrorAt (gaussianGraphRows x) U U') (gaussianGraphLaw G 5 p) :=
  c.integrable_gaussianErrorAt hp U U'

theorem Cut.observedErrorMean_empty (hp : 1 < p) (c : Cut G) (U U' : Finset V)
    (h : c.selected = ∅) : c.observedErrorMean (p := p) U U' = 0 :=
  c.gaussianErrorMean_empty hp U U' h

/-- The Gaussian cavity trace-distance bound once the local sector estimates hold. -/
theorem gaussian_mean_trace_decay (hp : 1 < p) (hdegree : ∀ u, G.degree u = 4)
    (w v : V) (order : Fin 4 ≃ G.neighborFinset v) (U U' : Finset V) (hv : v ∉ U) (hv' : v ∉ U')
    (t : ℕ) (hFar : t + 1 ≤ G.dist w v)
    (hlocal : Cut.LocalSectorBounds (G := G) w (fun c : Cut G ↦ c.observedErrorMean (p := p) U U')) :
    (∫ x, gaussianCavityDistance (G := G) (D := 5) (p := p) U U' v x ∂gaussianGraphLaw G 5 p) ≤
      50 * (49 / 50 : ℝ) ^ ((t : ℝ) / 2) :=
  mean_trace_decay_actual_of_local_sector_bounds hp hdegree w v order U U' hv hv' t hFar
    (fun c ↦ c.integrable_observedErrorAt hp U U') hlocal

end PEPSProofs.FrontierFive
