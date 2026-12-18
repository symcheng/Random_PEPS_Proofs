import PEPSProofs.ReadoutCavityTrace
import PEPSProofs.ReadoutClosedCavity
import PEPSProofs.ReadoutPositive
import PEPSProofs.ReadoutWick

/-! Conditional inverse-fourth estimates for the original graph with noisy
readout effects, after closing the specified inactive virtual legs. -/

open MeasureTheory QICLean.ComplexGaussian
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem closedConfig_card {v : V} (S : Finset (IncidentEdge G v)) :
    Fintype.card (ClosedConfig S D) = D ^ S.card := by
  simp [ClosedConfig]

private def numberedClosedConfig {v : V} (S : Finset (IncidentEdge G v)) :
    ClosedConfig S D ≃ Fin (D ^ S.card) :=
  (Fintype.equivFin _).trans (finCongr (closedConfig_card S))

private def numberedCavityConfig {v : V} (S : Finset (IncidentEdge G v)) :
    SiteIndex G D v ≃ Fin (D ^ S.card) × OpenConfig S D :=
  (closedOpenConfig S D).trans (numberedClosedConfig S |>.prodCongr (Equiv.refl _))

private def numberedCavitySample {v : V} (S : Finset (IncidentEdge G v)) :
    gaussianGraphSiteSample G D 2 v ≃ₗᵢ[ℝ] Sample (Fin 2 × (Fin (D ^ S.card) × OpenConfig S D)) :=
  reindexSample ((Equiv.refl _).prodCongr ((Fintype.equivFin _).symm.trans (numberedCavityConfig S)))

private theorem coordinate_numberedCavitySample {v : V} (S : Finset (IncidentEdge G v))
    (x : gaussianGraphSiteSample G D 2 v) (s : Fin 2) (i : Fin (D ^ S.card) × OpenConfig S D) :
    coordinate (s, i) (numberedCavitySample S x) =
      coordinate (s, (Fintype.equivFin _) ((numberedCavityConfig S).symm i)) x := by
  rw [numberedCavitySample, coordinate_reindexSample]
  rfl

private theorem numberedWeightedGram {v : V} (S : Finset (IncidentEdge G v))
    (x : gaussianGraphSamples G D 2) (w : V → Fin 2 → ℝ) :
    (weightedGram (gaussianGraphRows x) w v).submatrix (numberedCavityConfig S).symm (numberedCavityConfig S).symm =
      weightedClosedGram (w v) (numberedCavitySample S (x v)) := by
  ext i j
  simp only [Matrix.submatrix_apply, weightedGram, weightedClosedGram, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gaussianGraphRows]
  apply Finset.sum_congr rfl
  intro s _
  change _ = (w v s : ℂ) * (coordinate (s, i) (numberedCavitySample S (x v)) *
    conj (coordinate (s, j) (numberedCavitySample S (x v))))
  rw [coordinate_numberedCavitySample, coordinate_numberedCavitySample]

private theorem numberedCavityState {v : V} (S : Finset (IncidentEdge G v)) (M : SiteOperators G D)
    (τ : Matrix (OpenConfig S D) (OpenConfig S D) ℂ) (hM :
      (cavityState M v).submatrix (closedOpenConfig S D).symm (closedOpenConfig S D).symm =
        (((D : ℂ) ^ S.card)⁻¹ • (1 : Matrix (ClosedConfig S D) (ClosedConfig S D) ℂ)) ⊗ₖ τ) :
    (cavityState M v).submatrix (numberedCavityConfig S).symm (numberedCavityConfig S).symm =
      closedDensity τ (D ^ S.card) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h := congrArg (fun A : Matrix _ _ ℂ ↦ A ((numberedClosedConfig S).symm i, j)
    ((numberedClosedConfig S).symm k, l)) hM
  simpa [numberedCavityConfig, closedDensity, Matrix.kronecker_apply, Matrix.one_apply,
    (numberedClosedConfig S).symm.injective.eq_iff] using h

/-- Condition on all tensors outside `v`. If each selected leg sees an
inactive neighbor, the actual noisy insertion is a grouped Gaussian probe
on a single fixed trace-one open cavity. -/
theorem gaussianGraph_noisy_fixed_cavity_probe {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v))
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val)
    (r : gaussianGraphOutsideSamples G D 2 v)
    (hr : contraction (gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (r, 0))) q h U ≠ 0) :
    ∃ τ : Matrix (OpenConfig S D) (OpenConfig S D) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      ∀ x : gaussianGraphSiteSample G D 2 v,
        let A := gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (r, x))
        contraction A q h (insert v U) / contraction A q h U =
          closedWeightedProbe τ (effectWeight q h v) (numberedCavitySample S x) := by
  let w := effectWeight q h
  let z (x : gaussianGraphSiteSample G D 2 v) := (gaussianGraphSplit G D 2 v).symm (r, x)
  let A (x : gaussianGraphSiteSample G D 2 v) := gaussianGraphRows (z x)
  let M (x : gaussianGraphSiteSample G D 2 v) := activityOperators (weightedRows (A x) w) U
  have hw : ∀ v s, 0 ≤ w v s := effectWeight_nonneg hq hq₁ h
  have hR : partialContraction (weightedRows (A 0) w) U ≠ 0 := by
    simpa only [z, A, w, contraction_eq_partialContraction _ hq hq₁] using hr
  have h_edges : ∀ e ∈ S, ∃ u, v ≠ u ∧ ∃ f : IncidentEdge G u, e.val = f.val ∧ M 0 u = 1 := by
    intro e he
    obtain ⟨u, huv, hu, f, hef⟩ := hS e he
    exact ⟨u, huv, f, hef, by simp [M, activityOperators, hu]⟩
  obtain ⟨τ, hτ, ht, h_mat⟩ := cavityState_closed_submatrix (M 0) v S h_edges (fun _ ↦ ⟨0, Nat.pos_of_ne_zero hD⟩)
    hD (activity_cavityState_posSemidef _ U v) (activity_cavityState_trace_one _ U v hv hR)
  refine ⟨τ, hτ, ht, ?_⟩
  intro x
  change contraction (A x) q h (insert v U) / contraction (A x) q h U = _
  have h_kernel : cavityKernel (M x) v = cavityKernel (M 0) v := by
    apply cavityKernel_congr_off_root v
    intro u hu
    have hx := splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, x) ⟨u, hu⟩
    have h0 := splitFreshVertex_symm_off_root (A := gaussianGraphSiteSample G D 2) v (r, 0) ⟨u, hu⟩
    have hz : z x u = z 0 u := hx.trans h0.symm
    simp only [M, activityOperators, activeGram_weightedRows _ w hw, weightedGram, A, gaussianGraphRows, hz]
  have h_ray : cavityState (M x) v = cavityState (M 0) v := by simp only [cavityState, h_kernel]
  rw [contraction_eq_partialContraction _ hq hq₁, contraction_eq_partialContraction _ hq hq₁,
    activity_readout_eq_cavityTrace _ _ v hv hD]
  change (cavityState (M x) v * activeGram (weightedRows (A x) w) v).trace.re = _
  rw [h_ray, activeGram_weightedRows _ w hw]
  let e := numberedCavityConfig (D := D) S
  have hTrace : (((cavityState (M 0) v * weightedGram (A x) w v).submatrix e.symm e.symm).trace) =
      (cavityState (M 0) v * weightedGram (A x) w v).trace :=
    e.symm.sum_comp (fun i ↦ (cavityState (M 0) v * weightedGram (A x) w v) i i)
  rw [← hTrace, ← Matrix.submatrix_mul_equiv (cavityState (M 0) v) (weightedGram (A x) w v)
    e.symm e.symm e.symm, numberedCavityState S (M 0) τ h_mat]
  change (closedDensity τ (D ^ S.card) * (weightedGram (gaussianGraphRows (z x)) w v).submatrix
    (numberedCavityConfig S).symm (numberedCavityConfig S).symm).trace.re = _
  rw [numberedWeightedGram, closedWeightedProbe_eq_trace]
  have hz : z x v = x := splitFreshVertex_symm_root (A := gaussianGraphSiteSample G D 2) v (r, x)
  rw [hz]

/-- Conditional inverse fourth moments on the original PEPS sample.
`D ^ S.card` is the number of independent virtual closed labels and the
traced insertion uses both physical rows. -/
theorem gaussianGraph_noisy_cavity_inverse_fourth {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hD : D ≠ 0) (h : V → Option (Fin 2)) (U : Finset V) (v : V) (hv : v ∉ U)
    (S : Finset (IncidentEdge G v)) (hd : 4 < D ^ S.card)
    (hS : ∀ e ∈ S, ∃ w, v ≠ w ∧ w ∉ U ∧ ∃ f : IncidentEdge G w, e.val = f.val)
    (r : gaussianGraphOutsideSamples G D 2 v)
    (hr : contraction (gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (r, 0))) q h U ≠ 0) :
    let ratio (x : gaussianGraphSiteSample G D 2 v) :=
      let A := gaussianGraphRows ((gaussianGraphSplit G D 2 v).symm (r, x))
      contraction A q h (insert v U) / contraction A q h U
    Integrable (fun x ↦ (ratio x ^ 4)⁻¹) (gaussianGraphSiteLaw G D 2 v) ∧
      (∫ x, (ratio x ^ 4)⁻¹ ∂gaussianGraphSiteLaw G D 2 v) ≤ inverseFourth (D ^ S.card : ℕ) ∧
      (h v = none →
        (∫ x, (ratio x ^ 4)⁻¹ ∂gaussianGraphSiteLaw G D 2 v) ≤ inverseFourth (2 * D ^ S.card : ℕ)) := by
  classical
  intro ratio
  obtain ⟨τ, hτ, ht, h_eq⟩ := gaussianGraph_noisy_fixed_cavity_probe hq hq₁ hD h U v hv S hS r hr
  let e := numberedCavitySample (D := D) S
  let μ := gaussianGraphSiteLaw G D 2 v
  let ν := law (Fin 2 × (Fin (D ^ S.card) × OpenConfig S D))
  let f := closedWeightedProbe (d := D ^ S.card) τ (effectWeight q h v)
  let g (x : Sample (Fin 2 × (Fin (D ^ S.card) × OpenConfig S D))) := (f x ^ 4)⁻¹
  have he : MeasurePreserving e μ ν := reindexSample_measurePreserving _
  have h_bound := closedWeightedProbe_inverse_fourth hd τ hτ ht (effectWeight q h v)
    (effectWeight_nonneg hq hq₁ h v) (sum_effectWeight q h v)
  have hm : Measurable f := by
    unfold f closedWeightedProbe
    exact Finset.measurable_fun_sum _ fun s _ ↦
      ((measurable_gaussianProbeTrace τ).comp (closedRowBlock_measurePreserving s).measurable).const_mul _
  have hm' : Measurable g := (hm.pow_const 4).inv
  change ∀ x, ratio x = f (e x) at h_eq
  simp_rw [h_eq]
  change Integrable (fun x ↦ g (e x)) μ ∧ (∫ x, g (e x) ∂μ) ≤ _ ∧ (h v = none → (∫ x, g (e x) ∂μ) ≤ _)
  have h_integral : (∫ x, g (e x) ∂μ) = ∫ x, g x ∂ν := by
    rw [← integral_map he.aemeasurable hm'.aestronglyMeasurable, he.map_eq]
  refine ⟨(he.integrable_comp hm'.aestronglyMeasurable).mpr h_bound.1, ?_, ?_⟩
  · rw [h_integral]
    exact h_bound.2
  · intro hv'
    rw [h_integral]
    have hweight : effectWeight q h v = (fun _ ↦ (2 : ℝ)⁻¹) := by
      funext s
      norm_num [effectWeight, hv']
    have htraced (x : Sample (Fin 2 × (Fin (D ^ S.card) × OpenConfig S D))) :
        closedWeightedProbe τ (fun _ ↦ (2 : ℝ)⁻¹) x = closedTracedProbe τ x :=
      (closedTracedProbe_eq_closedWeightedProbe τ x).symm
    simp only [g, f, hweight, htraced]
    exact (closedTracedProbe_inverse_fourth (show 4 < 2 * D ^ S.card by omega) τ hτ ht).2

end PEPSProofs.ReadoutBorn
