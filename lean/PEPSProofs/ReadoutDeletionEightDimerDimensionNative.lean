import PEPSProofs.ReadoutDeletionEightDimerDimensionTariff
import PEPSProofs.ReadoutDeletionEightDimerNativeRatio

/-! Apply the dimension-uniform dimer tariff directly to the original
graph contraction on a cut with both endpoints active. -/

open MeasureTheory Matrix ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

namespace ReadoutGraphDimer

attribute [local instance] closedDimerBoundaryFintype openDimerBoundaryFintype
  openDimerBoundaryProductFintype endpointClosedFintype endpointOpenFintype
  endpointOpenConfigFintype endpointClosedConfigFintype endpointGaussianFintype ratioEndpointPhysicalFintype

def uniformDimerInsideIndex (P : ReadoutGraphDimer G) : Fin 2 ≃ P.sites :=
  P.vertex.trans (Equiv.subtypeEquivRight (fun _ ↦ by simp [seedCut]))

def uniformDimerCutGaussian (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (x : ReadoutCutInside G D P.sites) :
    EuclideanSpace ℂ (P.EndpointOpenConfig 1 S D × (P.EndpointPhysical 1 S D × Fin D)) ×
      EuclideanSpace ℂ (P.EndpointOpenConfig 0 S D × (P.EndpointPhysical 0 S D × Fin D)) :=
  (P.dimerEndpointGaussian 1 S D (x (P.uniformDimerInsideIndex 1)),
    P.dimerEndpointGaussian 0 S D (x (P.uniformDimerInsideIndex 0)))

set_option maxHeartbeats 800000 in
theorem measurePreserving_uniformDimerCutGaussian (P : ReadoutGraphDimer G)
    (S : Finset P.outside.BoundaryEdge) :
    MeasurePreserving (P.uniformDimerCutGaussian S) (readoutCutInsideLaw G D P.sites)
      ((stdGaussian _).prod (stdGaussian _)) := by
  let _ : Fintype P.sites := Subtype.fintype _
  let μ (v : P.sites) := gaussianGraphSiteLaw G D 2 v.val
  let _ (v : P.sites) : SigmaFinite (μ v) :=
    inferInstanceAs (SigmaFinite (law (Fin 2 × Fin (Fintype.card (SiteIndex G D v.val)))))
  let _ (i : Fin 2) : SigmaFinite (μ (P.uniformDimerInsideIndex i)) := inferInstance
  have h₁ := (measurePreserving_piCongrLeft μ P.uniformDimerInsideIndex).symm _
  have h₂ := measurePreserving_piFinTwo (fun i ↦ μ (P.uniformDimerInsideIndex i))
  have h₃ := Measure.measurePreserving_swap (μ := μ (P.uniformDimerInsideIndex 0)) (ν := μ (P.uniformDimerInsideIndex 1))
  have h₄ := (P.dimerEndpointGaussian_measurePreserving 1 S D).prod
    (P.dimerEndpointGaussian_measurePreserving 0 S D)
  have hComp := h₄.comp (h₃.comp (h₂.comp h₁))
  convert hComp using 1
  · funext x
    rfl
  · rfl

private theorem inverseEnergy_ge_ofReal_inv {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (ENNReal.ofReal t⁻¹) ^ r ≤ readoutInverseEnergy r t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, _root_.inv_zero, readoutInverseEnergy, ENNReal.ofReal_zero, ENNReal.inv_zero]
    rw [ENNReal.top_rpow_of_pos hr]
    exact le_top
  · rw [readoutInverseEnergy, ENNReal.ofReal_inv_of_pos h]

set_option maxHeartbeats 1400000 in
/-- The conditional moment on the actual product-law cut, for two
active, fully traced neighbors at every bond dimension at least six. -/
theorem readoutCut_traced_dimer_core_moment_uniform (P : ReadoutGraphDimer G) (hD : 6 ≤ D)
    (S : Finset P.outside.BoundaryEdge) (U : Finset V) (hU : P.sites ⊆ U)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (hL : h P.left = none) (hR : h P.right = none)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    (hcL : Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i)
    (hcR : Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j)
    (hClosed : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ReadoutCutRatioMoment (G := G) (D := D) P.sites q h U (U \ P.sites) (8 / 3)
      ((ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ)) ^ (4 / 3 : ℝ)) := by
  classical
  let C := P.sites
  let N := U \ C
  let e := readoutCutIso G D C
  let μ := readoutCutInsideLaw G D C
  let ν := readoutCutOutsideLaw G D C
  let f := deletionContraction (G := G) (D := D) q h N
  have hm : Measurable (fun z ↦ f (e.symm z)) := (deletionContraction_measurable _ _ _).comp e.symm.measurable
  have hAe : ∀ᵐ z ∂μ.prod ν, 0 < f (e.symm z) := by
    have hGlobal := (gaussianGraph_contraction_ae_pos (G := G) hq hq₁ (by omega : D ≠ 0)).mono
      (fun x hx ↦ hx h N)
    exact ((readoutCutIso_measurePreserving (G := G) D C).symm e).quasiMeasurePreserving.ae hGlobal
  have hExt : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, 0 < f (e.symm (x, y)) :=
    (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun x y ↦ 0 < f (e.symm (x, y)))
      (measurableSet_lt measurable_const hm)).mp (Measure.ae_ae_of_ae_prod hAe)
  unfold ReadoutCutRatioMoment
  filter_upwards [hExt] with y hy
  change ∀ᵐ x ∂μ, 0 < f (e.symm (x, y)) at hy
  obtain ⟨x₀, hDen⟩ := hy.exists
  let z₀ := e.symm (x₀, y)
  let A₀ := weightedRows (gaussianGraphRows z₀) (effectWeight q h)
  have hAmp : P.outside.cutAmplitude A₀ N = P.outside.cutAmplitude A₀ U := by
    apply P.outside.cutAmplitude_congr (fun _ ↦ rfl)
    intro v
    have hv : v.val ∉ C := v.property
    simp [N, Finset.mem_sdiff, hv]
  have hGram : P.outside.cutGram A₀ N = P.outside.cutGram A₀ U := by
    simp only [FrontierFive.Cut.cutGram, hAmp]
  have hTrace : (P.outside.cutGram A₀ U).trace ≠ 0 := by
    intro hn
    change 0 < contraction (gaussianGraphRows z₀) q h N at hDen
    rw [contraction_eq_partialContraction _ hq.le hq₁.le,
      seedCut_partialContraction_inactive A₀ N C Finset.sdiff_disjoint] at hDen
    change 0 < (D : ℝ) ^ _ * (P.outside.cutGram A₀ N).trace.re / (D : ℝ) ^ _ at hDen
    rw [hGram, hn, Complex.zero_re, mul_zero, zero_div] at hDen
    exact lt_irrefl _ hDen
  obtain ⟨φ, hφ, hRatio⟩ := P.exists_nativeGaussianDimerRatio (D := D) (by omega) S z₀ U hU
    hq.le hq₁.le h hL hR hTrace hClosed
  have ha : P.endpointPhysicalCard 0 S D = 2 * D ^ i := by rw [endpointPhysicalCard_eq, hcL]
  have hb : P.endpointPhysicalCard 1 S D = 2 * D ^ j := by rw [endpointPhysicalCard_eq, hcR]
  let e₁ : P.EndpointPhysical 0 S D ≃ Fin (2 * D ^ i) := (Fintype.equivFin _).trans (finCongr ha)
  let e₂ : P.EndpointPhysical 1 S D ≃ Fin (2 * D ^ j) := (Fintype.equivFin _).trans (finCongr hb)
  let test (z : EuclideanSpace ℂ (P.EndpointOpenConfig 1 S D × (P.EndpointPhysical 1 S D × Fin D)) ×
        EuclideanSpace ℂ (P.EndpointOpenConfig 0 S D × (P.EndpointPhysical 0 S D × Fin D))) :=
    readoutInverseEnergy (8 / 3)
      (‖readoutDimerVector φ.ofLp (readoutDimerScale (2 * D ^ i) (2 * D ^ j) D) z.2 z.1‖ ^ 2)
  have hT := readoutDimerMoment_core_tariff_uniform_of_equiv hD hi hij hj e₁ e₂ φ hφ
  change (∫⁻ z, test z ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤ _ at hT
  have hMeas : Measurable test := measurable_readoutDimerVector_inverse _ _ _
  rw [← (P.measurePreserving_uniformDimerCutGaussian S).lintegral_comp hMeas] at hT
  have hPoint (x : ReadoutCutInside G D C) :
      deletionForwardRatio q h U N (e.symm (x, y)) ^ (8 / 3 : ℝ) ≤ test (P.uniformDimerCutGaussian S x) := by
    let z := e.symm (x, y)
    have hext (v : P.outside.Remaining) : z v.val = z₀ v.val := by
      exact (readoutCutIso_symm_outside C x y ⟨v.val, v.property⟩).trans
        (readoutCutIso_symm_outside C x₀ y ⟨v.val, v.property⟩).symm
    have hZ := hRatio z hext
    change deletionContraction q h U z / deletionContraction q h N z = _ at hZ
    change ENNReal.ofReal (deletionContraction q h N z / deletionContraction q h U z) ^ (8 / 3 : ℝ) ≤ _
    rw [← inv_div, hZ, ha, hb]
    have hx₁ : z (P.vertex 0).val = x (P.uniformDimerInsideIndex 0) :=
      readoutCutIso_symm_inside C x y (P.uniformDimerInsideIndex 0)
    have hx₂ : z (P.vertex 1).val = x (P.uniformDimerInsideIndex 1) :=
      readoutCutIso_symm_inside C x y (P.uniformDimerInsideIndex 1)
    simp only [hx₁, hx₂, test, uniformDimerCutGaussian]
    exact inverseEnergy_ge_ofReal_inv (by norm_num) (sq_nonneg _)
  have hPow := (ENNReal.rpow_le_rpow (lintegral_mono hPoint) (by norm_num : 0 ≤ (3 / 4 : ℝ))).trans hT
  have hFinal := ENNReal.rpow_le_rpow hPow (by norm_num : 0 ≤ (4 / 3 : ℝ))
  rwa [← ENNReal.rpow_mul, show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hFinal

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn
