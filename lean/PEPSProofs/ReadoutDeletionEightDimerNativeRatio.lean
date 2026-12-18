import PEPSProofs.ReadoutDeletionEightDimerGaussianAmplitude
import PEPSProofs.ReadoutDeletionEightDimerPurifiedRatio
import PEPSProofs.ReadoutDeletionEightDimerMomentReindex
import PEPSProofs.ReadoutDeletionNearHalfSupport

/-! The original noisy adjacent-pair quotient is exactly the squared
normalized dimer vector with a fixed unit exterior purification. -/

open MeasureTheory Matrix ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ReadoutGraphDimer

attribute [local instance] closedDimerBoundaryFintype openDimerBoundaryFintype
  openDimerBoundaryProductFintype endpointClosedFintype endpointOpenFintype
  endpointOpenConfigFintype endpointClosedConfigFintype endpointGaussianFintype

local instance ratioEndpointPhysicalFintype (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) : Fintype (P.EndpointPhysical i S D) :=
  instFintypeProd _ _

/-- The true endpoint physical row count, including fully closed labels
on that endpoint. -/
def endpointPhysicalCard (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) : ℕ :=
  Fintype.card (P.EndpointPhysical i S D)

omit [DecidableRel G.Adj] in
theorem endpointPhysicalCard_eq (P : ReadoutGraphDimer G) (i : Fin 2)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :
    P.endpointPhysicalCard i S D =
      2 * D ^ Fintype.card (P.RestrictedEndpointBoundary i (fun e ↦ e ∈ S)) := by
  simp [endpointPhysicalCard, EndpointPhysical, EndpointClosedConfig]

private theorem endpointPhysicalCard_mul (P : ReadoutGraphDimer G)
    (S : Finset P.outside.BoundaryEdge) (D : ℕ) :
    P.endpointPhysicalCard 0 S D * P.endpointPhysicalCard 1 S D = 4 * D ^ S.card := by
  have h := Fintype.card_congr (P.restrictedBoundaryLabelEquiv (fun e ↦ e ∈ S) D)
  have hCard : Fintype.card (ClosedBoundary S D) = D ^ S.card := by
    simp [ClosedBoundary]
  change Fintype.card (ClosedBoundary S D) =
    Fintype.card (P.EndpointClosedConfig 0 S D × P.EndpointClosedConfig 1 S D) at h
  rw [hCard, Fintype.card_prod] at h
  simp only [endpointPhysicalCard, EndpointPhysical, Fintype.card_prod, Fintype.card_fin]
  rw [h]
  ring

theorem squared_dimerScale (a b D : ℕ) :
    ‖readoutDimerScale a b D‖ ^ 2 = (4 * (a : ℝ) * b * D)⁻¹ := by
  rw [readoutDimerScale, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 4 * (a : ℝ) * b * D)]

set_option maxHeartbeats 1200000 in
/-- Fix the original outside tensors and their noisy weights. On each
choice of the two endpoint tensors, the original contraction quotient
equals the squared normalized Gaussian dimer output for one fixed
unit exterior purification. -/
theorem exists_nativeGaussianDimerRatio (P : ReadoutGraphDimer G) {D : ℕ} (hD : 0 < D)
    (S : Finset P.outside.BoundaryEdge) (x₀ : gaussianGraphSamples G D 2) (U : Finset V)
    (hU : P.sites ⊆ U) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : V → Option (Fin 2)) (hL : h P.left = none) (hR : h P.right = none)
    (hTrace : (P.outside.cutGram (weightedRows (gaussianGraphRows x₀) (effectWeight q h)) U).trace ≠ 0)
    (hClosed : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ∃ φ : EuclideanSpace ℂ
        (P.EndpointOpenConfig 0 S D × (P.EndpointOpenConfig 1 S D × OpenBoundary S D)),
      ‖φ‖ = 1 ∧ ∀ x : gaussianGraphSamples G D 2,
        (∀ v : P.outside.Remaining, x v.val = x₀ v.val) →
        contraction (gaussianGraphRows x) q h U / contraction (gaussianGraphRows x) q h (U \ P.sites) =
          ‖readoutDimerVector φ.ofLp (readoutDimerScale (P.endpointPhysicalCard 0 S D)
            (P.endpointPhysicalCard 1 S D) D)
            (P.dimerEndpointGaussian 0 S D (x (P.vertex 0).val))
            (P.dimerEndpointGaussian 1 S D (x (P.vertex 1).val))‖ ^ 2 := by
  let labC := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∈ S) D
  let labO := P.restrictedBoundaryLabelEquiv (fun e ↦ e ∉ S) D
  let w := effectWeight q h
  obtain ⟨ψ, hψ, hRatio⟩ := P.exists_purifiedDimerRatio S
    (weightedRows (gaussianGraphRows x₀) w) U hU hD hTrace hClosed
  let φ := readoutDimerBoundarySource labO ψ
  have hφ : ‖φ‖ = 1 := by
    change ‖readoutDimerBoundarySource labO ψ‖ = 1
    rw [LinearIsometryEquiv.norm_map, hψ]
  refine ⟨φ, hφ, ?_⟩
  intro x hX
  let A := weightedRows (gaussianGraphRows x) w
  let gx := P.dimerEndpointGaussian 0 S D (x (P.vertex 0).val)
  let gy := P.dimerEndpointGaussian 1 S D (x (P.vertex 1).val)
  have hOutside (v : P.outside.Remaining) :
      A v.val = weightedRows (gaussianGraphRows x₀) w v.val := by
    funext s z
    simp only [A, weightedRows, gaussianGraphRows, hX v]
  rw [contraction_eq_partialContraction (gaussianGraphRows x) hq hq₁,
    contraction_eq_partialContraction (gaussianGraphRows x) hq hq₁, hRatio A hOutside]
  have hEntry (s : ClosedBoundary S D) (t : OpenBoundary S D) (o : Fin 2 × Fin 2) :
      P.closedOpenInsideAmplitude S A U o (s, t) =
        (4 : ℂ)⁻¹ * ∑ k : Fin D, gx ((labO t).1, (o.1, (labC s).1), k) *
          gy ((labO t).2, (o.2, (labC s).2), k) := by
    let b := (splitDimerBoundary S D).symm (s, t)
    have hA := P.activeCutAmplitude_gaussian_dimer S x q h hL hR U hU o.1 o.2 b
    dsimp only at hA
    have hb : splitDimerBoundary S D b = (s, t) := (splitDimerBoundary S D).apply_symm_apply _
    rw [hb] at hA
    exact hA
  simp_rw [hEntry]
  rw [readoutDimer_purified_array_eq_norm labO labC ψ ((4 : ℂ)⁻¹) gx gy]
  let a := P.endpointPhysicalCard 0 S D
  let b := P.endpointPhysicalCard 1 S D
  change ‖readoutDimerVector φ.ofLp (4 : ℂ)⁻¹ gx gy‖ ^ 2 /
    ((D : ℝ) ^ S.card * D) = ‖readoutDimerVector φ.ofLp (readoutDimerScale a b D) gx gy‖ ^ 2
  rw [readoutDimerVector_norm_sq_scale φ.ofLp (4 : ℂ)⁻¹ gx gy,
    readoutDimerVector_norm_sq_scale φ.ofLp (readoutDimerScale a b D) gx gy, squared_dimerScale]
  have hCount : (a : ℝ) * b = 4 * (D : ℝ) ^ S.card := by
    exact_mod_cast P.endpointPhysicalCard_mul S D
  have hScale : (4 * (a : ℝ) * b * D) = 16 * (D : ℝ) ^ S.card * D := by
    rw [mul_assoc 4, hCount]
    ring
  rw [hScale, norm_inv]
  norm_num [div_eq_mul_inv, mul_inv]
  ring

private def dimerInsideIndex (P : ReadoutGraphDimer G) : Fin 2 ≃ P.sites :=
  P.vertex.trans (Equiv.subtypeEquivRight (fun _ ↦ by simp [seedCut]))

private def dimerCutGaussian (P : ReadoutGraphDimer G) (S : Finset P.outside.BoundaryEdge)
    (x : ReadoutCutInside G 6 P.sites) :
    EuclideanSpace ℂ (P.EndpointOpenConfig 1 S 6 × (P.EndpointPhysical 1 S 6 × Fin 6)) ×
      EuclideanSpace ℂ (P.EndpointOpenConfig 0 S 6 × (P.EndpointPhysical 0 S 6 × Fin 6)) :=
  (P.dimerEndpointGaussian 1 S 6 (x (P.dimerInsideIndex 1)),
    P.dimerEndpointGaussian 0 S 6 (x (P.dimerInsideIndex 0)))

set_option maxHeartbeats 800000 in
private theorem measurePreserving_dimerCutGaussian (P : ReadoutGraphDimer G)
    (S : Finset P.outside.BoundaryEdge) :
    MeasurePreserving (P.dimerCutGaussian S) (readoutCutInsideLaw G 6 P.sites)
      ((stdGaussian _).prod (stdGaussian _)) := by
  let _ : Fintype P.sites := Subtype.fintype _
  let μ (v : P.sites) := gaussianGraphSiteLaw G 6 2 v.val
  let _ (v : P.sites) : SigmaFinite (μ v) :=
    inferInstanceAs (SigmaFinite (law (Fin 2 × Fin (Fintype.card (SiteIndex G 6 v.val)))))
  let _ (i : Fin 2) : SigmaFinite (μ (P.dimerInsideIndex i)) := inferInstance
  have h₁ := (measurePreserving_piCongrLeft μ P.dimerInsideIndex).symm _
  have h₂ := measurePreserving_piFinTwo (fun i ↦ μ (P.dimerInsideIndex i))
  have h₃ := Measure.measurePreserving_swap (μ := μ (P.dimerInsideIndex 0)) (ν := μ (P.dimerInsideIndex 1))
  have h₄ := (P.dimerEndpointGaussian_measurePreserving 1 S 6).prod
    (P.dimerEndpointGaussian_measurePreserving 0 S 6)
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
active, fully traced neighbors at bond dimension six. -/
theorem readoutCut_traced_dimer_core_moment (P : ReadoutGraphDimer G)
    (S : Finset P.outside.BoundaryEdge) (U : Finset V) (hU : P.sites ⊆ U)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (hL : h P.left = none) (hR : h P.right = none)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    (hcL : Fintype.card (P.RestrictedEndpointBoundary 0 (fun e ↦ e ∈ S)) = i)
    (hcR : Fintype.card (P.RestrictedEndpointBoundary 1 (fun e ↦ e ∈ S)) = j)
    (hClosed : ∀ e ∈ S, ∀ v : P.outside.Remaining,
      (e.val.val.1 = v.val ∨ e.val.val.2 = v.val) → v.val ∉ U) :
    ReadoutCutRatioMoment (G := G) (D := 6) P.sites q h U (U \ P.sites) (8 / 3)
      ((ENNReal.ofReal (EightDimerCertificate.dimerTariff i j : ℝ)) ^ (4 / 3 : ℝ)) := by
  classical
  let C := P.sites
  let N := U \ C
  let e := readoutCutIso G 6 C
  let μ := readoutCutInsideLaw G 6 C
  let ν := readoutCutOutsideLaw G 6 C
  let f := deletionContraction (G := G) (D := 6) q h N
  have hm : Measurable (fun z ↦ f (e.symm z)) := (deletionContraction_measurable _ _ _).comp e.symm.measurable
  have hAe : ∀ᵐ z ∂μ.prod ν, 0 < f (e.symm z) := by
    have hGlobal := (gaussianGraph_contraction_ae_pos (G := G) hq hq₁ (by decide : (6 : ℕ) ≠ 0)).mono
      (fun x hx ↦ hx h N)
    exact ((readoutCutIso_measurePreserving (G := G) 6 C).symm e).quasiMeasurePreserving.ae hGlobal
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
    change 0 < (6 : ℝ) ^ _ * (P.outside.cutGram A₀ N).trace.re / (6 : ℝ) ^ _ at hDen
    rw [hGram, hn, Complex.zero_re, mul_zero, zero_div] at hDen
    exact lt_irrefl _ hDen
  obtain ⟨φ, hφ, hRatio⟩ := P.exists_nativeGaussianDimerRatio (D := 6) (by decide) S z₀ U hU
    hq.le hq₁.le h hL hR hTrace hClosed
  have ha : P.endpointPhysicalCard 0 S 6 = 2 * 6 ^ i := by rw [endpointPhysicalCard_eq, hcL]
  have hb : P.endpointPhysicalCard 1 S 6 = 2 * 6 ^ j := by rw [endpointPhysicalCard_eq, hcR]
  let e₁ : P.EndpointPhysical 0 S 6 ≃ Fin (2 * 6 ^ i) := (Fintype.equivFin _).trans (finCongr ha)
  let e₂ : P.EndpointPhysical 1 S 6 ≃ Fin (2 * 6 ^ j) := (Fintype.equivFin _).trans (finCongr hb)
  let test (z : EuclideanSpace ℂ (P.EndpointOpenConfig 1 S 6 × (P.EndpointPhysical 1 S 6 × Fin 6)) ×
        EuclideanSpace ℂ (P.EndpointOpenConfig 0 S 6 × (P.EndpointPhysical 0 S 6 × Fin 6))) :=
    readoutInverseEnergy (8 / 3)
      (‖readoutDimerVector φ.ofLp (readoutDimerScale (2 * 6 ^ i) (2 * 6 ^ j) 6) z.2 z.1‖ ^ 2)
  have hT := readoutDimerMoment_core_tariff_of_equiv hi hij hj e₁ e₂ φ hφ
  change (∫⁻ z, test z ∂(stdGaussian _).prod (stdGaussian _)) ^ (3 / 4 : ℝ) ≤ _ at hT
  have hMeas : Measurable test := measurable_readoutDimerVector_inverse _ _ _
  rw [← (P.measurePreserving_dimerCutGaussian S).lintegral_comp hMeas] at hT
  have hPoint (x : ReadoutCutInside G 6 C) :
      deletionForwardRatio q h U N (e.symm (x, y)) ^ (8 / 3 : ℝ) ≤ test (P.dimerCutGaussian S x) := by
    let z := e.symm (x, y)
    have hext (v : P.outside.Remaining) : z v.val = z₀ v.val := by
      exact (readoutCutIso_symm_outside C x y ⟨v.val, v.property⟩).trans
        (readoutCutIso_symm_outside C x₀ y ⟨v.val, v.property⟩).symm
    have hZ := hRatio z hext
    change deletionContraction q h U z / deletionContraction q h N z = _ at hZ
    change ENNReal.ofReal (deletionContraction q h N z / deletionContraction q h U z) ^ (8 / 3 : ℝ) ≤ _
    rw [← inv_div, hZ, ha, hb]
    have hx₁ : z (P.vertex 0).val = x (P.dimerInsideIndex 0) :=
      readoutCutIso_symm_inside C x y (P.dimerInsideIndex 0)
    have hx₂ : z (P.vertex 1).val = x (P.dimerInsideIndex 1) :=
      readoutCutIso_symm_inside C x y (P.dimerInsideIndex 1)
    simp only [hx₁, hx₂, test, dimerCutGaussian]
    exact inverseEnergy_ge_ofReal_inv (by norm_num) (sq_nonneg _)
  have hPow := (ENNReal.rpow_le_rpow (lintegral_mono hPoint) (by norm_num : 0 ≤ (3 / 4 : ℝ))).trans hT
  have hFinal := ENNReal.rpow_le_rpow hPow (by norm_num : 0 ≤ (4 / 3 : ℝ))
  rwa [← ENNReal.rpow_mul, show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hFinal

end ReadoutGraphDimer

end PEPSProofs.ReadoutBorn
