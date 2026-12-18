import PEPSProofs.FrontierContactCoordinates
import PEPSProofs.FrontierLocalReduction

/-! Combine the two actual contact terms in the squared frontier norm. -/

open Classical MeasureTheory Matrix
open scoped Matrix ComplexOrder

namespace PEPSProofs.FrontierFive.Cut

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

local instance (c : Cut G) (x : V) : DecidableEq (c.OtherSelectedEdge x) := Classical.decEq _

def contactParentOutput (c : Cut G) (x : V) (A : SiteRows G D p) (U : Finset V) :
    Matrix (c.ContactOutput x D) (c.ContactOutput x D) ℂ :=
  (c.selectedState A U).submatrix (c.splitSelectedFrontier x).symm (c.splitSelectedFrontier x).symm

def contactMatrixCoordinates (c : Cut G) (x : V) (hx : x ∉ c.removed) (z : gaussianGraphSamples G D p)
    (U U' : Finset V) (q : c.ContactCoordinate x D) : ℂ :=
  let A := gaussianGraphRows z
  let T := c.contactInput x hx A U'
  let X := T - c.contactInput x hx A U
  let L := bathChannel (c.selectedRootRows x (c.activeRootChannelRows x hx A))
  c.contactCoordinateLinear x hx q (Matrix.tensorMapId L X) / ((Matrix.tensorMapId L T).trace.re : ℂ)

def contactScalarCoordinates (c : Cut G) (x : V) (hx : x ∉ c.removed) (z : gaussianGraphSamples G D p)
    (U U' : Finset V) (q : c.ContactCoordinate x D) : ℂ :=
  let A := gaussianGraphRows z
  let Y := c.contactLocalOutput x hx A U
  let Z := c.contactLocalOutput x hx A U'
  ((Z.trace - Y.trace) / Z.trace) * c.contactCoordinateLinear x hx q (c.contactParentOutput x A U)

def contactDifferenceCoordinates (c : Cut G) (x : V) (hx : x ∉ c.removed) (z : gaussianGraphSamples G D p)
    (U U' : Finset V) (q : c.ContactCoordinate x D) : ℂ :=
  let A := gaussianGraphRows z
  c.contactCoordinateLinear x hx q (c.contactParentOutput x A U' - c.contactParentOutput x A U)

theorem contactMatrixEnergy_eq_coordinates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U U' : Finset V) :
    c.contactMatrixEnergy x hx z U U' = ∑ q, Complex.normSq (c.contactMatrixCoordinates x hx z U U' q) := rfl

private theorem tensorMapId_sub_explicit {I O S : Type*} (L : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ)
    (T R : Matrix (I × S) (I × S) ℂ) :
    Matrix.tensorMapId L (T - R) = Matrix.tensorMapId L T - Matrix.tensorMapId L R :=
  (Matrix.tensorMapIdLM L).map_sub T R

set_option maxHeartbeats 900000 in
theorem contactMatrixCoordinates_eq_localOutput_sub (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U U' : Finset V) (q : c.ContactCoordinate x D) :
    let Y := c.contactLocalOutput x hx (gaussianGraphRows z) U
    let Z := c.contactLocalOutput x hx (gaussianGraphRows z) U'
    c.contactMatrixCoordinates x hx z U U' q = c.contactCoordinateLinear x hx q (Z - Y) / (Z.trace.re : ℂ) := by
  unfold contactMatrixCoordinates contactLocalOutput
  dsimp only
  rw [tensorMapId_sub_explicit]

theorem contactScalarEnergy_eq_coordinates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (z : gaussianGraphSamples G D p) (U U' : Finset V) :
    c.contactScalarEnergy x hx z U U' = ∑ q, Complex.normSq (c.contactScalarCoordinates x hx z U U' q) := by
  rw [contactScalarEnergy, c.observedProfileEnergy_eq_contactCoordinates x hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact (Complex.normSq_mul _ _).symm

set_option maxHeartbeats 1500000 in
theorem contactDifferenceCoordinates_ae_sub [NeZero D] (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (U U' : Finset V) (hU : x ∈ U) (hU' : x ∈ U') :
    ∀ᵐ z ∂gaussianGraphLaw G D p, c.contactDifferenceCoordinates x hx z U U' =
      c.contactMatrixCoordinates x hx z U U' - c.contactScalarCoordinates x hx z U U' := by
  filter_upwards [gaussianCut_trace_ne_zero_ae (G := G) (D := D) (p := p) (NeZero.ne D) hp] with z hz
  let A := gaussianGraphRows z
  let Y := c.contactLocalOutput x hx A U
  let Z := c.contactLocalOutput x hx A U'
  have hY0 : Y.trace ≠ 0 := c.contactLocalOutput_trace_ne_zero x hx A U hU (hz c U) (hz (c.fullDeletion x) U)
  have hZ0 : Z.trace ≠ 0 :=
    c.contactLocalOutput_trace_ne_zero x hx A U' hU' (hz c U') (hz (c.fullDeletion x) U')
  have hY : c.contactParentOutput x A U = Y.trace⁻¹ • Y :=
    c.selectedState_eq_contactLocalOutput x hx A U hU (hz (c.fullDeletion x) U)
  have hZ : c.contactParentOutput x A U' = Z.trace⁻¹ • Z :=
    c.selectedState_eq_contactLocalOutput x hx A U' hU' (hz (c.fullDeletion x) U')
  have ht : (Z.trace.re : ℂ) = Z.trace := c.contactLocalOutput_trace_ofReal x hx A U'
  funext q
  let P := c.contactCoordinateLinear x hx q
  rw [Pi.sub_apply, c.contactMatrixCoordinates_eq_localOutput_sub x hx z U U' q]
  change P (c.contactParentOutput x A U' - c.contactParentOutput x A U) =
    P (Z - Y) / (Z.trace.re : ℂ) -
      ((Z.trace - Y.trace) / Z.trace) * P (c.contactParentOutput x A U)
  rw [hY, hZ, ht]
  exact normalizedCoordinate_sub P Y Z hY0 hZ0

private theorem measurable_matrixTrace {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {f : Ω → Matrix I I ℂ} (hf : Measurable f) : Measurable fun z ↦ (f z).trace := by
  unfold Matrix.trace
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hf)

private theorem measurable_matrixSub {Ω I : Type*} [MeasurableSpace Ω]
    {f g : Ω → Matrix I I ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z ↦ f z - g z := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).sub
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg))

private theorem measurable_matrixTerm {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {Y Z : Ω → Matrix I I ℂ} {P : Matrix I I ℂ → ℂ} (hY : Measurable Y) (hZ : Measurable Z)
    (hP : Measurable P) : Measurable fun z ↦ P (Z z - Y z) / ((Z z).trace.re : ℂ) :=
  (hP.comp (measurable_matrixSub hZ hY)).div
    (Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp
      (measurable_matrixTrace hZ)))

private theorem measurable_scalarTerm {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {Y Z R : Ω → Matrix I I ℂ} {P : Matrix I I ℂ → ℂ} (hY : Measurable Y) (hZ : Measurable Z)
    (hR : Measurable R) (hP : Measurable P) :
    Measurable fun z ↦ (((Z z).trace - (Y z).trace) / (Z z).trace) * P (R z) :=
  (((measurable_matrixTrace hZ).sub (measurable_matrixTrace hY)).div
    (measurable_matrixTrace hZ)).mul (hP.comp hR)

set_option maxHeartbeats 1400000 in
theorem measurable_contactMatrixCoordinates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U U' : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.contactMatrixCoordinates x hx z U U') := by
  apply Measurable.of_eval
  intro q
  have hY := c.measurable_contactLocalOutput (D := D) (p := p) x hx U
  have hZ := c.measurable_contactLocalOutput (D := D) (p := p) x hx U'
  have hm := measurable_matrixTerm hY hZ (c.contactCoordinateLinear_continuous x hx q).measurable
  simpa only [c.contactMatrixCoordinates_eq_localOutput_sub x hx] using hm

set_option maxHeartbeats 1400000 in
theorem measurable_contactScalarCoordinates (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (U U' : Finset V) :
    Measurable (fun z : gaussianGraphSamples G D p ↦ c.contactScalarCoordinates x hx z U U') := by
  apply Measurable.of_eval
  intro q
  have hY := c.measurable_contactLocalOutput (D := D) (p := p) x hx U
  have hZ := c.measurable_contactLocalOutput (D := D) (p := p) x hx U'
  have hParent : Measurable (fun z : gaussianGraphSamples G D p ↦ c.contactParentOutput x (gaussianGraphRows z) U) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    let e := (c.splitSelectedFrontier (D := D) x).symm
    exact (measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp
      (c.measurable_gaussianSelectedState U))
  exact measurable_scalarTerm hY hZ hParent (c.contactCoordinateLinear_continuous x hx q).measurable

set_option maxHeartbeats 1700000 in
theorem gaussianErrorMean_active_contact_of_scalar [NeZero D] (hD : 2 ≤ D) (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (hsel : 0 < (c.profile x).1) (U U' : Finset V) (hU : x ∈ U) (hU' : x ∈ U')
    (b : ℝ) (hInt : Integrable (fun z ↦ c.contactScalarEnergy x hx z U U') (gaussianGraphLaw G D p))
    (hScalar : (∫ z, c.contactScalarEnergy x hx z U U' ∂gaussianGraphLaw G D p) ≤ b) :
    let E := fun d : Cut G ↦ d.gaussianErrorMean (D := D) (p := p) U U'
    let a := p * D ^ (c.profile x).2
    let o := (c.profile x).1
    let k := a * D ^ o
    let A := (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / (D : ℝ) ^ 2) ^ o / (a : ℝ)) *
      ∑ J ∈ (c.freshNeighbors x).powerset, (1 / (D : ℝ)) ^ ((c.freshNeighbors x) \ J).card * E (c.child x J true)
    E c ≤ (Real.sqrt A + Real.sqrt b) ^ 2 := by
  intro E a o k A
  let μ := gaussianGraphLaw G D p
  obtain ⟨hMA, hA⟩ := c.integral_actual_contact_matrix_charge_at hD x hx hp hsel U U'
  have hAE := c.contactDifferenceCoordinates_ae_sub (D := D) x hx hp U U' hU hU'
  have hId (z : gaussianGraphSamples G D p) : c.observedErrorAt (gaussianGraphRows z) U U' =
      ∑ q, Complex.normSq (c.contactDifferenceCoordinates x hx z U U' q) :=
    c.observedErrorAt_eq_contactCoordinates x hx (gaussianGraphRows z) U U'
  change (∫ z, c.observedErrorAt (gaussianGraphRows z) U U' ∂μ) ≤ _
  simp_rw [hId]
  apply integral_coordinate_sub_energy_le hAE
    (c.measurable_contactMatrixCoordinates x hx U U') (c.measurable_contactScalarCoordinates x hx U U')
  · simpa only [← c.contactMatrixEnergy_eq_coordinates x hx] using hMA
  · simpa only [← c.contactScalarEnergy_eq_coordinates x hx] using hInt
  · simpa only [← c.contactMatrixEnergy_eq_coordinates x hx] using hA
  · simpa only [← c.contactScalarEnergy_eq_coordinates x hx] using hScalar

set_option maxHeartbeats 1700000 in
theorem observedErrorMean_active_contact_of_scalar (c : Cut G) (x : V) (hx : x ∉ c.removed)
    (hp : 1 < p) (hsel : 0 < (c.profile x).1) (U U' : Finset V) (hU : x ∈ U) (hU' : x ∈ U')
    (b : ℝ) (hInt : Integrable (fun z ↦ c.contactScalarEnergy x hx z U U') (gaussianGraphLaw G 5 p))
    (hScalar : (∫ z, c.contactScalarEnergy x hx z U U' ∂gaussianGraphLaw G 5 p) ≤ b) :
    let E := fun d : Cut G ↦ d.observedErrorMean (p := p) U U'
    E c ≤ (Real.sqrt (c.matrixError x E) + Real.sqrt b) ^ 2 := by
  intro E
  let μ := gaussianGraphLaw G 5 p
  obtain ⟨hMA, hA⟩ := c.integral_actual_contact_matrix_charge x hx hp hsel U U'
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hEq2 := (charges_at_two (c.profile x).1 (c.profile x).2).2.1
  have hMono := (charges_decrease (by norm_num : (2 : ℝ) ≤ 2) hp2 hsel (c.profile x).2).2.1
  have hChild : 0 ≤ c.childErrors x (c.matrixChoices x) true E := by
    unfold childErrors
    exact Finset.sum_nonneg fun J _ ↦ mul_nonneg (by unfold choiceCoefficient; positivity)
      (observedErrorMean_nonneg _ U U')
  have hA' : (∫ z, c.contactMatrixEnergy x hx z U U' ∂μ) ≤ c.matrixError x E :=
    hA.trans (mul_le_mul_of_nonneg_right (hMono.trans_eq hEq2) hChild)
  have hAE := c.contactDifferenceCoordinates_ae_sub (D := 5) x hx hp U U' hU hU'
  have hId (z : gaussianGraphSamples G 5 p) : c.observedErrorAt (gaussianGraphRows z) U U' =
      ∑ q, Complex.normSq (c.contactDifferenceCoordinates x hx z U U' q) :=
    c.observedErrorAt_eq_contactCoordinates x hx (gaussianGraphRows z) U U'
  change (∫ z, c.observedErrorAt (gaussianGraphRows z) U U' ∂μ) ≤ _
  simp_rw [hId]
  apply integral_coordinate_sub_energy_le hAE
    (c.measurable_contactMatrixCoordinates x hx U U') (c.measurable_contactScalarCoordinates x hx U U')
  · simpa only [← c.contactMatrixEnergy_eq_coordinates x hx] using hMA
  · simpa only [← c.contactScalarEnergy_eq_coordinates x hx] using hInt
  · simpa only [← c.contactMatrixEnergy_eq_coordinates x hx] using hA'
  · simpa only [← c.contactScalarEnergy_eq_coordinates x hx] using hScalar

end

end PEPSProofs.FrontierFive.Cut
