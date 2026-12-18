import PEPSProofs.CheckerboardNineProjection
import PEPSProofs.BornTiltExterior
import PEPSProofs.FrontierCutPositivity
import PEPSProofs.ReadoutHistory

/-! The two active Gaussian tensors retain one physical row at every measured endpoint. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open MeasureTheory Matrix ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal
open FrontierFive.Cut ReadoutGraphDimer

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D : ℕ}

attribute [local instance] closedDimerBoundaryFintype openDimerBoundaryFintype
  openDimerBoundaryProductFintype endpointClosedFintype endpointOpenFintype
  endpointOpenConfigFintype endpointClosedConfigFintype endpointGaussianFintype ratioEndpointPhysicalFintype

def copied (H : Finset V) (y : H → Fin 2) (z : gaussianGraphSamples G D 2) :
    gaussianGraphSamples G D 2 :=
  fun v ↦ WithLp.toLp 2 fun j ↦ z v ((pick H y v j.1.1, j.1.2), j.2)

theorem copied_rows (H : Finset V) (y : H → Fin 2) (z : gaussianGraphSamples G D 2) :
    gaussianGraphRows (copied H y z) = bornDefectRows (gaussianGraphRows z) H y := by
  funext v s i
  by_cases hv : v ∈ H <;> simp [copied, pick, bornDefectRows, hv, gaussianGraphRows, coordinate_apply]

theorem copied_endpoint (H : Finset V) (y : H → Fin 2) (P : ReadoutGraphDimer G)
    (S : Finset P.outside.BoundaryEdge) (i : Fin 2) (z : gaussianGraphSamples G D 2) :
    P.dimerEndpointGaussian i S D (copied H y z (P.vertex i).val) =
      replicateRows (select H y (P.vertex i).val) (P.dimerEndpointGaussian i S D (z (P.vertex i).val)) := by
  ext1 a
  rfl

set_option maxHeartbeats 1000000 in
theorem selected_ratio (hD : 0 < D) (H : Finset V) (y : H → Fin 2)
    (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (U : Finset V) (hU : P.sites ⊆ U) (z₀ : gaussianGraphSamples G D 2)
    (hTrace : (P.outside.cutGram (bornDefectRows (gaussianGraphRows z₀) H y) U).trace ≠ 0)
    (hf : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ∃ φ : EuclideanSpace ℂ
        (P.EndpointOpenConfig 0 S D × (P.EndpointOpenConfig 1 S D × OpenBoundary S D)),
      ‖φ‖ = 1 ∧ ∀ z : gaussianGraphSamples G D 2,
        (∀ v : P.outside.Remaining, z v.val = z₀ v.val) →
        let A := bornDefectRows (gaussianGraphRows z) H y
        partialContraction A U / partialContraction A (U \ P.sites) =
          ‖readoutDimerVector φ.ofLp (readoutDimerScale (P.endpointPhysicalCard 0 S D)
            (P.endpointPhysicalCard 1 S D) D)
            (replicateRows (select H y P.left) (P.dimerEndpointGaussian 0 S D (z P.left)))
            (replicateRows (select H y P.right) (P.dimerEndpointGaussian 1 S D (z P.right)))‖ ^ 2 := by
  have he : weightedRows (gaussianGraphRows (copied H y z₀)) (effectWeight 0 (fun _ ↦ none)) =
      bornDefectRows (gaussianGraphRows z₀) H y := by
    rw [copied_rows]
    funext v s i
    norm_num [weightedRows, effectWeight]
  obtain ⟨φ, hp, h⟩ := P.exists_nativeGaussianDimerRatio hD S (copied H y z₀) U hU
    (q := 0) le_rfl zero_le_one (fun _ ↦ none) rfl rfl (by rwa [he]) hf
  refine ⟨φ, hp, ?_⟩
  intro z hz
  have hx (v : P.outside.Remaining) : copied H y z v.val = copied H y z₀ v.val := by
    simp only [copied, hz v]
  have ht := h (copied H y z) hx
  rw [contraction_empty_history, contraction_empty_history, copied_rows,
    copied_endpoint, copied_endpoint] at ht
  exact ht

theorem exterior_trace (hD : 0 < D) (H : Finset V) (y : H → Fin 2)
    (P : ReadoutGraphDimer G) (U : Finset V) :
    ∀ᵐ w ∂readoutCutOutsideLaw G D P.sites, ∃ x : ReadoutCutInside G D P.sites,
      let z := (readoutCutIso G D P.sites).symm (x, w)
      (P.outside.cutGram (bornDefectRows (gaussianGraphRows z) H y) U).trace ≠ 0 := by
  let μ := readoutCutInsideLaw G D P.sites
  let ν := readoutCutOutsideLaw G D P.sites
  let e := readoutCutIso G D P.sites
  have hp := ((readoutCutIso_measurePreserving (G := G) D P.sites).symm e).comp
    (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  have ha := hp.quasiMeasurePreserving.ae
    (gaussianGraph_bornDefect_ae_pos (G := G) hD.ne' (by decide) H y)
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with w hw
  obtain ⟨x, hx⟩ := hw.exists
  exact ⟨x, cutGram_trace_ne_zero_of_partialContraction_pos _ U (hx U) P.outside⟩

theorem inverse_energy_le {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ (-r)) ≤ readoutInverseEnergy r x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, readoutInverseEnergy, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.top_rpow_of_pos (by linarith : 0 < r)]
    exact le_top
  exact (readoutInverseEnergy_of_pos (by linarith) h).ge

set_option maxHeartbeats 1400000 in
theorem native_moment (hD : 0 < D) (H : Finset V) (y : H → Fin 2)
    (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (U : Finset V) (hU : P.sites ⊆ U)
    (hf : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U)
    (r : ℝ := 4) (hpow : 1 ≤ r := by norm_num) :
    ∀ᵐ w ∂readoutCutOutsideLaw G D P.sites,
      (∫⁻ x, let z := (readoutCutIso G D P.sites).symm (x, w)
             let A := bornDefectRows (gaussianGraphRows z) H y
             ENNReal.ofReal ((partialContraction A U / partialContraction A (U \ P.sites)) ^ (-r))
          ∂readoutCutInsideLaw G D P.sites) ≤
        readoutDimerDimensionMoment
          ((2 - mark H P.left) * Fintype.card (P.EndpointClosedConfig 0 S D))
          ((2 - mark H P.right) * Fintype.card (P.EndpointClosedConfig 1 S D)) D r := by
  classical
  filter_upwards [exterior_trace hD H y P U] with w hw
  obtain ⟨x₀, ht⟩ := hw
  let e := readoutCutIso G D P.sites
  let z₀ := e.symm (x₀, w)
  obtain ⟨φ, hφ, hr⟩ := selected_ratio hD H y P S U hU z₀ ht hf
  have hm := selected_moment hpow H y P.left P.right D
    (P.measurePreserving_uniformDimerCutGaussian (D := D) S) φ hφ
  refine le_trans (lintegral_mono ?_) hm
  intro x
  let z := e.symm (x, w)
  have hext (v : P.outside.Remaining) : z v.val = z₀ v.val :=
    (readoutCutIso_symm_outside P.sites x w ⟨v.val, v.property⟩).trans
      (readoutCutIso_symm_outside P.sites x₀ w ⟨v.val, v.property⟩).symm
  have hl : z P.left = x (P.uniformDimerInsideIndex 0) :=
    readoutCutIso_symm_inside P.sites x w (P.uniformDimerInsideIndex 0)
  have hr' : z P.right = x (P.uniformDimerInsideIndex 1) :=
    readoutCutIso_symm_inside P.sites x w (P.uniformDimerInsideIndex 1)
  let A := bornDefectRows (gaussianGraphRows z) H y
  change ENNReal.ofReal ((partialContraction A U / partialContraction A (U \ P.sites)) ^ (-r)) ≤ _
  dsimp only [A]
  rw [hr z hext, hl, hr']
  exact inverse_energy_le hpow (sq_nonneg _)

end PEPSProofs.ReadoutBorn.CheckerboardNine
