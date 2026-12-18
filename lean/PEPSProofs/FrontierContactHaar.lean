import PEPSProofs.FrontierContactTrace
import PEPSProofs.FrontierInitialObservable

/-! Weighted Haar averaging for the actual normalized cut at contact. -/

open Matrix MeasureTheory
open scoped Matrix BigOperators Kronecker ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

open FrontierHaar

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

theorem weighted_haar_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (es : List (Endpoint D))
    (σ : Ω → BoundaryMatrix es) (weight f : Ω → ℝ)
    (hσ : Measurable σ) (hw : Measurable weight) (hw₀ : ∀ z, 0 ≤ weight z)
    (hwInt : Integrable weight μ) (hf : Measurable f)
    (hPos : ∀ᵐ z ∂μ, (σ z).PosSemidef) (hTrace : ∀ᵐ z ∂μ, (σ z).trace = 1)
    (hRotate : ∀ u : BoundarySample es, ∃ R : Ω → Ω, MeasurePreserving R μ μ ∧
      ∀ z, weight z * boundaryEnergy es (σ z) u = f (R z)) :
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ boundaryFactor es * ∫ z, weight z ∂μ := by
  obtain ⟨hJoint, hBound⟩ := integral_weighted_boundaryEnergy_le es σ weight hσ hw hw₀ hwInt hPos hTrace
  obtain ⟨u₀, hu₀⟩ := hJoint.prod_left_ae.exists
  obtain ⟨R₀, hR₀, hEq₀⟩ := hRotate u₀
  simp_rw [hEq₀] at hu₀
  refine ⟨(hR₀.integrable_comp hf.aestronglyMeasurable).mp hu₀, ?_⟩
  have hFixed (u : BoundarySample es) :
      (∫ z, weight z * boundaryEnergy es (σ z) u ∂μ) = ∫ z, f z ∂μ := by
    obtain ⟨R, hR, hEq⟩ := hRotate u
    simp_rw [hEq]
    have hm := integral_map (μ := μ) hR.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [hR.map_eq] at hm
    exact hm.symm
  rw [integral_prod_symm _ hJoint] at hBound
  simpa only [hFixed, integral_const, probReal_univ, smul_eq_mul, one_mul] using hBound

set_option maxHeartbeats 650000 in
/-- Use a finite series witness for the native product rotation, so the same
series can transport weights invariant under every individual endpoint update. -/
theorem exists_cutBoundaryDensity_rotateSeriesAt [NeZero D] (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (u : BoundarySample (c.cutHaarListAt D p hp)) :
    let L := boundaryAction (c.cutHaarListAt D p hp) u
    ∃ as : c.EndpointOperations c.selectedEndpoints D p,
      ∀ z, c.cutBoundaryDensityAt (D := D) p hp (gaussianGraphRows (c.rotateGraphSeries c.selectedEndpoints as z)) U =
        Lᴴ * c.cutBoundaryDensityAt (D := D) p hp (gaussianGraphRows z) U * L := by
  classical
  let S := c.selectedEndpoints
  let W := c.boundaryUnitaryFamilyAt (D := D) p hp u
  let A := c.familyMatrix S (fun v ↦ (W v : Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ))
  let J := (1 : Matrix (c.ExteriorLabels S D) (c.ExteriorLabels S D) ℂ)
  let e := (c.cutBoundaryIndexAt (D := D) p hp).symm
  obtain ⟨as, has⟩ := c.exists_series_action_eq_family S (fun v ↦ star (W v))
  refine ⟨as, fun z ↦ ?_⟩
  let R := c.rotateGraphSeries S as
  have hs : c.familyMatrix S (fun v ↦ ((star (W v)) : Matrix _ _ ℂ)) = Aᴴ := by
    change c.familyMatrix S (fun v ↦ (W v : Matrix (c.EndpointRows v.val D p)
      (c.EndpointRows v.val D p) ℂ)ᴴ) = Aᴴ
    exact (c.familyMatrix_conjTranspose S (fun v ↦ (W v : Matrix (c.EndpointRows v.val D p)
      (c.EndpointRows v.val D p) ℂ))).symm
  have hAt := c.groupedDensity_rotateSeries U S hS as z
  dsimp only at hAt
  rw [has] at hAt
  let As := c.familyMatrix S (fun v ↦ ((star (W v)) :
    Matrix (c.EndpointRows v.val D p) (c.EndpointRows v.val D p) ℂ))
  change c.groupedDensity (gaussianGraphRows (R z)) U S =
    (As ⊗ₖ J) * c.groupedDensity (gaussianGraphRows z) U S * (As ⊗ₖ J)ᴴ at hAt
  rw [show As = Aᴴ from hs] at hAt
  have hUnit : Jᴴ * J = 1 := by
    dsimp only [J]
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  have hpart := Matrix.partialTraceRight_kronecker_conj_of_right_isometry Aᴴ J hUnit
    (c.groupedDensity (gaussianGraphRows z) U S)
  have he := c.boundaryAction_eq_familyAt (D := D) p hp u
  rw [he]
  change (Matrix.partialTraceRight (c.groupedDensity (gaussianGraphRows (R z)) U S)).submatrix e e =
    (A.submatrix e e)ᴴ * (Matrix.partialTraceRight (c.groupedDensity (gaussianGraphRows z) U S)).submatrix e e *
      A.submatrix e e
  rw [hAt, hpart, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
  rfl


/-- A nonnegative weight invariant under the graph's native endpoint
rotations stays inside the Haar average of the actual selected cut energy. -/
theorem weighted_observedProfileEnergy_leAt [NeZero D] (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (U : Finset V) (hS : c.selectedEndpoints ⊆ U)
    (weight : gaussianGraphSamples G D p → ℝ) (hw : Measurable weight) (hw₀ : ∀ z, 0 ≤ weight z)
    (hwInt : Integrable weight (gaussianGraphLaw G D p))
    (hInvariant : ∀ (as : c.EndpointOperations c.selectedEndpoints D p) z,
      weight (c.rotateGraphSeries c.selectedEndpoints as z) = weight z) :
    let μ := gaussianGraphLaw G D p
    let f := fun z ↦ weight z * c.observedProfileEnergy (gaussianGraphRows z) U
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ boundaryFactor (c.cutHaarListAt D p hp) * ∫ z, weight z ∂μ := by
  intro μ f
  let es := c.cutHaarListAt D p hp
  let σ := fun z : gaussianGraphSamples G D p ↦ c.cutBoundaryDensityAt (D := D) p hp (gaussianGraphRows z) U
  have hσ := c.measurable_cutBoundaryDensityAt (D := D) p hp U
  have hPos : ∀ᵐ z ∂μ, (σ z).PosSemidef :=
    ae_of_all _ (fun z ↦ c.cutBoundaryDensity_posSemidefAt (D := D) p hp (gaussianGraphRows z) U)
  have hTrace : ∀ᵐ z ∂μ, (σ z).trace = 1 := by
    filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (NeZero.ne D) (p := p) (by omega)] with z hz
    exact c.cutBoundaryDensity_traceAt (D := D) p hp (gaussianGraphRows z) U hS (hz c U)
  have hEnergy : Measurable (fun z : gaussianGraphSamples G D p ↦
      c.observedProfileEnergy (gaussianGraphRows z) U) := by
    simp_rw [← c.cutBoundaryEnergy_eq_observedProfileAt (D := D) p hp _ U hS]
    simp_rw [boundaryEnergy_eq_sum_trace]
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact ((continuous_id.matrix_mul continuous_const).matrix_trace.norm.pow 2).measurable.comp hσ
  refine weighted_haar_of_measurePreserving μ es σ weight f hσ hw hw₀ hwInt (hw.mul hEnergy) hPos hTrace ?_
  intro u
  obtain ⟨as, hconj⟩ := c.exists_cutBoundaryDensity_rotateSeriesAt (D := D) p hp U hS u
  let R := c.rotateGraphSeries c.selectedEndpoints as
  refine ⟨R, c.rotateGraphSeries_measurePreserving c.selectedEndpoints as, fun z ↦ ?_⟩
  change weight z * boundaryEnergy es (σ z) u = weight (R z) * c.observedProfileEnergy (gaussianGraphRows (R z)) U
  rw [hInvariant as z, boundaryEnergy_eq_conj, ← hconj z,
    c.cutBoundaryEnergy_eq_observedProfileAt (D := D) p hp (gaussianGraphRows (R z)) U hS]

theorem exists_cutBoundaryDensity_rotateSeries (c : Cut G) (p : ℕ) (hp : 2 ≤ p) (U : Finset V)
    (hS : c.selectedEndpoints ⊆ U) (u : BoundarySample (c.cutHaarList p hp)) :
    let L := boundaryAction (c.cutHaarList p hp) u
    ∃ as : c.EndpointOperations c.selectedEndpoints 5 p,
      ∀ z, c.cutBoundaryDensity p hp (gaussianGraphRows (c.rotateGraphSeries c.selectedEndpoints as z)) U =
        Lᴴ * c.cutBoundaryDensity p hp (gaussianGraphRows z) U * L :=
  c.exists_cutBoundaryDensity_rotateSeriesAt (D := 5) p hp U hS u

theorem weighted_observedProfileEnergy_le (c : Cut G) (p : ℕ) (hp : 2 ≤ p)
    (U : Finset V) (hS : c.selectedEndpoints ⊆ U)
    (weight : gaussianGraphSamples G 5 p → ℝ) (hw : Measurable weight) (hw₀ : ∀ z, 0 ≤ weight z)
    (hwInt : Integrable weight (gaussianGraphLaw G 5 p))
    (hInvariant : ∀ (as : c.EndpointOperations c.selectedEndpoints 5 p) z,
      weight (c.rotateGraphSeries c.selectedEndpoints as z) = weight z) :
    let μ := gaussianGraphLaw G 5 p
    let f := fun z ↦ weight z * c.observedProfileEnergy (gaussianGraphRows z) U
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ boundaryFactor (c.cutHaarList p hp) * ∫ z, weight z ∂μ :=
  c.weighted_observedProfileEnergy_leAt (D := 5) p hp U hS weight hw hw₀ hwInt hInvariant

end

end PEPSProofs.FrontierFive.Cut
