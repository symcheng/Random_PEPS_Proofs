import PEPSProofs.ReadoutDeletionEightDimerNativeRatio
import PEPSProofs.ReadoutDeletionEightDimerSeedAnalytic

/-! Connect the fully traced initial dimer bound to the noisy contraction
on the original two independent site tensors. -/

open MeasureTheory Matrix ProbabilityTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ReadoutGraphDimer

attribute [local instance] openDimerBoundaryFintype endpointClosedFintype endpointOpenFintype
  endpointOpenConfigFintype endpointClosedConfigFintype endpointGaussianFintype

private def initialDimerRowEquiv (P : ReadoutGraphDimer G) (i : Fin 2) (D : ℕ) :
    P.EndpointPhysical i ∅ D ≃ Fin 2 := by
  have h : IsEmpty (P.RestrictedEndpointBoundary i (fun e ↦ e ∈ (∅ : Finset P.outside.BoundaryEdge))) :=
    ⟨fun e ↦ Finset.notMem_empty _ e.property⟩
  let _ : Unique (P.EndpointClosedConfig i ∅ D) :=
    ⟨⟨fun e ↦ (h.false e).elim⟩, fun f ↦ funext fun e ↦ (h.false e).elim⟩
  exact Equiv.prodUnique _ _

private def initialDimerGaussianEquiv (P : ReadoutGraphDimer G) (i : Fin 2) (D : ℕ) :
    EuclideanSpace ℂ (P.EndpointOpenConfig i ∅ D × (P.EndpointPhysical i ∅ D × Fin D)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℂ (P.EndpointOpenConfig i ∅ D × (Fin 2 × Fin D)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ
    ((Equiv.refl _).prodCongr ((P.initialDimerRowEquiv i D).prodCongr (Equiv.refl _)))

private def initialDimerGaussian (P : ReadoutGraphDimer G) (i : Fin 2) (D : ℕ)
    (x : gaussianGraphSiteSample G D 2 (P.vertex i).val) :
    EuclideanSpace ℂ (P.EndpointOpenConfig i ∅ D × (Fin 2 × Fin D)) :=
  P.initialDimerGaussianEquiv i D (P.dimerEndpointGaussian i ∅ D x)

private theorem initialDimerGaussian_measurePreserving (P : ReadoutGraphDimer G) (i : Fin 2) (D : ℕ) :
    MeasurePreserving (P.initialDimerGaussian i D) (gaussianGraphSiteLaw G D 2 (P.vertex i).val)
      (stdGaussian _) := by
  let e := P.initialDimerGaussianEquiv i D
  have h : MeasurePreserving e (stdGaussian _) (stdGaussian _) :=
    ⟨e.continuous.measurable, stdGaussian_map _⟩
  exact h.comp (P.dimerEndpointGaussian_measurePreserving i ∅ D)

private theorem norm_initialDimerGaussian (P : ReadoutGraphDimer G) (D : ℕ)
    (φ : P.EndpointOpenConfig 0 ∅ D × (P.EndpointOpenConfig 1 ∅ D × OpenBoundary
      (∅ : Finset P.outside.BoundaryEdge) D) → ℂ) (c : ℂ)
    (x : gaussianGraphSiteSample G D 2 (P.vertex 0).val)
    (y : gaussianGraphSiteSample G D 2 (P.vertex 1).val) :
    ‖readoutDimerVector φ c (P.initialDimerGaussian 0 D x) (P.initialDimerGaussian 1 D y)‖ =
      ‖readoutDimerVector φ c (P.dimerEndpointGaussian 0 ∅ D x) (P.dimerEndpointGaussian 1 ∅ D y)‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ
    ((P.initialDimerRowEquiv 0 D).prodCongr ((P.initialDimerRowEquiv 1 D).prodCongr
      (Equiv.refl (OpenBoundary (∅ : Finset P.outside.BoundaryEdge) D))))
  have h :
      readoutDimerVector φ c (P.initialDimerGaussian 0 D x) (P.initialDimerGaussian 1 D y) =
        e (readoutDimerVector φ c (P.dimerEndpointGaussian 0 ∅ D x) (P.dimerEndpointGaussian 1 ∅ D y)) := by
    ext1 z
    rfl
  rw [h, e.norm_map]

private def initialDimerInsideIndex (P : ReadoutGraphDimer G) : Fin 2 ≃ P.sites :=
  P.vertex.trans (Equiv.subtypeEquivRight (fun _ ↦ by simp [seedCut]))

private def initialDimerCutGaussian (P : ReadoutGraphDimer G) (D : ℕ)
    (x : ReadoutCutInside G D P.sites) :
    EuclideanSpace ℂ (P.EndpointOpenConfig 1 ∅ D × (Fin 2 × Fin D)) ×
      EuclideanSpace ℂ (P.EndpointOpenConfig 0 ∅ D × (Fin 2 × Fin D)) :=
  (P.initialDimerGaussian 1 D (x (P.initialDimerInsideIndex 1)),
    P.initialDimerGaussian 0 D (x (P.initialDimerInsideIndex 0)))

set_option maxHeartbeats 800000 in
private theorem measurePreserving_initialDimerCutGaussian (P : ReadoutGraphDimer G) (D : ℕ) :
    MeasurePreserving (P.initialDimerCutGaussian D) (readoutCutInsideLaw G D P.sites)
      ((stdGaussian _).prod (stdGaussian _)) := by
  let _ : Fintype P.sites := Subtype.fintype _
  let μ (v : P.sites) := gaussianGraphSiteLaw G D 2 v.val
  let _ (v : P.sites) : SigmaFinite (μ v) :=
    inferInstanceAs (SigmaFinite (law (Fin 2 × Fin (Fintype.card (SiteIndex G D v.val)))))
  let e := P.initialDimerInsideIndex
  let _ (i : Fin 2) : SigmaFinite (μ (e i)) := inferInstance
  have h₁ := (measurePreserving_piCongrLeft μ e).symm _
  have h₂ := measurePreserving_piFinTwo (fun i ↦ μ (e i))
  have h₃ := Measure.measurePreserving_swap (μ := μ (e 0)) (ν := μ (e 1))
  have h₄ := (P.initialDimerGaussian_measurePreserving 1 D).prod (P.initialDimerGaussian_measurePreserving 0 D)
  have hComp := h₄.comp (h₃.comp (h₂.comp h₁))
  convert hComp using 1
  · funext x
    rfl
  · rfl

set_option maxHeartbeats 1400000 in
/-- The fully traced two-site seed is a conditional inverse moment of
the original contraction on its actual cut samples, for every D≥6. -/
theorem readoutCut_traced_initial_dimer_moment (P : ReadoutGraphDimer G) {D : ℕ} (hD : 6 ≤ D)
    (U : Finset V) (hU : P.sites ⊆ U) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (hL : h P.left = none) (hR : h P.right = none) :
    ReadoutCutRatioMoment (G := G) (D := D) P.sites q h U (U \ P.sites) (8 / 3)
      (readoutDimerSeedBound D (8 / 3)) := by
  classical
  let C := P.sites
  let N := U \ C
  let e := readoutCutIso G D C
  let μ := readoutCutInsideLaw G D C
  let ν := readoutCutOutsideLaw G D C
  let f := deletionContraction (G := G) (D := D) q h N
  have hD₀ : 0 < D := by omega
  have hm : Measurable (fun z ↦ f (e.symm z)) := (deletionContraction_measurable _ _ _).comp e.symm.measurable
  have hAe : ∀ᵐ z ∂μ.prod ν, 0 < f (e.symm z) := by
    have hGlobal := (gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD₀.ne').mono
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
  obtain ⟨φ, hφ, hRatio⟩ := P.exists_nativeGaussianDimerRatio hD₀ ∅ z₀ U hU hq.le hq₁.le h hL hR
    hTrace (fun e he ↦ (Finset.notMem_empty e he).elim)
  have hCard (i : Fin 2) : P.endpointPhysicalCard i ∅ D = 2 :=
    (Fintype.card_congr (P.initialDimerRowEquiv i D)).trans (Fintype.card_fin _)
  let test (z : EuclideanSpace ℂ (P.EndpointOpenConfig 1 ∅ D × (Fin 2 × Fin D)) ×
        EuclideanSpace ℂ (P.EndpointOpenConfig 0 ∅ D × (Fin 2 × Fin D))) :=
    readoutInverseEnergy (8 / 3) (‖readoutDimerVector φ.ofLp (readoutDimerScale 2 2 D) z.2 z.1‖ ^ 2)
  have hT := readoutDimerMoment_initial_le hD₀ (by norm_num : (1 : ℝ) ≤ 8 / 3) φ hφ
  change (∫⁻ z, test z ∂(stdGaussian _).prod (stdGaussian _)) ≤ _ at hT
  have hMeas : Measurable test := measurable_readoutDimerVector_inverse _ _ _
  rw [← (P.measurePreserving_initialDimerCutGaussian D).lintegral_comp hMeas] at hT
  refine (lintegral_mono fun x ↦ ?_).trans hT
  let z := e.symm (x, y)
  have hext (v : P.outside.Remaining) : z v.val = z₀ v.val :=
    (readoutCutIso_symm_outside C x y ⟨v.val, v.property⟩).trans
      (readoutCutIso_symm_outside C x₀ y ⟨v.val, v.property⟩).symm
  have hZ := hRatio z hext
  change deletionContraction q h U z / deletionContraction q h N z = _ at hZ
  change ENNReal.ofReal (deletionContraction q h N z / deletionContraction q h U z) ^ (8 / 3 : ℝ) ≤ _
  rw [← inv_div, hZ, hCard, hCard]
  have hx₁ : z (P.vertex 0).val = x (P.initialDimerInsideIndex 0) :=
    readoutCutIso_symm_inside C x y (P.initialDimerInsideIndex 0)
  have hx₂ : z (P.vertex 1).val = x (P.initialDimerInsideIndex 1) :=
    readoutCutIso_symm_inside C x y (P.initialDimerInsideIndex 1)
  simp only [hx₁, hx₂, test, initialDimerCutGaussian]
  rw [P.norm_initialDimerGaussian D φ.ofLp (readoutDimerScale 2 2 D)
    (x (P.initialDimerInsideIndex 0)) (x (P.initialDimerInsideIndex 1))]
  let u := ‖readoutDimerVector φ.ofLp (readoutDimerScale 2 2 D)
      (P.dimerEndpointGaussian 0 ∅ D (x (P.initialDimerInsideIndex 0)))
      (P.dimerEndpointGaussian 1 ∅ D (x (P.initialDimerInsideIndex 1)))‖ ^ 2
  change (ENNReal.ofReal u⁻¹) ^ (8 / 3 : ℝ) ≤ readoutInverseEnergy (8 / 3) u
  have hu₀ : 0 ≤ u := sq_nonneg _
  rcases hu₀.eq_or_lt with hu | hu
  · rw [← hu, readoutInverseEnergy, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
    exact le_top
  · rw [readoutInverseEnergy, ENNReal.ofReal_inv_of_pos hu]

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn
