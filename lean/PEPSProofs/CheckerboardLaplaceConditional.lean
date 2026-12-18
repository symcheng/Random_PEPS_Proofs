import PEPSProofs.CheckerboardGammaCertificate
import PEPSProofs.GaussianDeletion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! The signed checkerboard Laplace ray. The readout `Y` is kept on its original
sample space so the tilt uses the same Gaussian draw as the readout. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The unnormalized scalar Laplace transform along a fixed ray. -/
def checkerboardRayMass (μ : Measure Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(t * Y ω)) ∂μ

/-- The mean of the scaled readout at fixed positive ray parameter. -/
def checkerboardRayMean (μ : Measure Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ :=
  (∫ ω, (t * Y ω) * Real.exp (-(t * Y ω)) ∂μ) / checkerboardRayMass μ Y t

private theorem checkerboard_integrable_ray_exp {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-(t * Y ω))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hY₀] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hω))

/-- The normalization in the conditional mean is positive on a positive ray. -/
theorem checkerboardRayMass_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) {t : ℝ} (ht : 0 ≤ t) :
    0 < checkerboardRayMass μ Y t := by
  unfold checkerboardRayMass
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (checkerboard_integrable_ray_exp hY hY₀ ht)]
  have hSupport : Function.support (fun ω ↦ Real.exp (-(t * Y ω))) = univ := by
    ext ω
    simp [Function.mem_support, (Real.exp_pos _).ne']
  simp [hSupport]

/-- Differentiate the ray Laplace transform under the original sample law. -/
theorem hasDerivAt_checkerboardRayMass {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hYint : Integrable Y μ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (checkerboardRayMass μ Y)
      (∫ ω, -Y ω * Real.exp (-(t * Y ω)) ∂μ) t := by
  let F (s : ℝ) (ω : Ω) := Real.exp (-(s * Y ω))
  let F' (s : ℝ) (ω : Ω) := -Y ω * Real.exp (-(s * Y ω))
  have hMeas (s : ℝ) : Measurable (F s) := by dsimp [F]; fun_prop
  have hMeas' (s : ℝ) : Measurable (F' s) := by dsimp [F']; fun_prop
  have hBound : ∀ᵐ ω ∂μ, ∀ s ∈ Ioi (0 : ℝ), ‖F' s ω‖ ≤ Y ω := by
    filter_upwards [hY₀] with ω hω s hs
    have hExp : Real.exp (-(s * Y ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hω))
    simp only [F', norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hω, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hω hExp
  have hDiff : ∀ᵐ ω ∂μ, ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun r ↦ F r ω) (F' s ω) s := by
    filter_upwards [] with ω s _
    simpa [F, F', mul_comm] using (((hasDerivAt_id s).mul_const (Y ω)).neg.exp)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds ht)
    (Eventually.of_forall fun s ↦ (hMeas s).aestronglyMeasurable)
    (checkerboard_integrable_ray_exp hY hY₀ ht.le) (hMeas' t).aestronglyMeasurable
    hBound hYint hDiff).2

/-- The scaled tilted mean is the negative logarithmic derivative `-t Z'/Z`. -/
theorem checkerboardRayMean_eq_neg_logDeriv {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hYint : Integrable Y μ)
    {t : ℝ} (ht : 0 < t) : checkerboardRayMean μ Y t =
      -t * deriv (checkerboardRayMass μ Y) t / checkerboardRayMass μ Y t := by
  rw [(hasDerivAt_checkerboardRayMass hY hY₀ hYint ht).deriv]
  unfold checkerboardRayMean
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

/-- Lebesgue measure on the positive ray, times the original sample law. -/
def checkerboardRayBase (μ : Measure Ω) : Measure (ℝ × Ω) :=
  (volume.restrict (Ioi 0)).prod μ

/-- The unnormalized Laplace tilt, including the ray Jacobian. -/
def checkerboardRayWeight (b : ℝ → ℝ) (Y : Ω → ℝ) (z : ℝ × Ω) : ℝ :=
  z.1 ^ 2 * b z.1 * Real.exp (-(z.1 * Y z.2))

/-- The joint law whose conditional mean enters the signed comparison. -/
def checkerboardRayJoint (μ : Measure Ω) (b : ℝ → ℝ) (Y : Ω → ℝ) : Measure (ℝ × Ω) :=
  (checkerboardRayBase μ).withDensity (fun z ↦ ENNReal.ofReal (checkerboardRayWeight b Y z))

/-- The information retained when conditioning on the ray parameter. -/
abbrev checkerboardRayParameter (Ω : Type*) : MeasurableSpace (ℝ × Ω) :=
  MeasurableSpace.comap Prod.fst (borel ℝ)

private theorem checkerboardRayParameter_le :
    checkerboardRayParameter Ω ≤ (inferInstance : MeasurableSpace (ℝ × Ω)) :=
  measurable_fst.comap_le

private theorem measurable_checkerboardRayMean {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) : Measurable (checkerboardRayMean μ Y) := by
  have h₁ : Measurable (fun z : ℝ × Ω ↦ Real.exp (-(z.1 * Y z.2))) := by fun_prop
  have h₂ : Measurable (fun z : ℝ × Ω ↦ (z.1 * Y z.2) * Real.exp (-(z.1 * Y z.2))) := by
    fun_prop
  exact h₂.stronglyMeasurable.integral_prod_right'.measurable.div
    h₁.stronglyMeasurable.integral_prod_right'.measurable

private theorem checkerboardRayBase_ae_positive (μ : Measure Ω) :
    ∀ᵐ z ∂checkerboardRayBase μ, z.1 ∈ Ioi (0 : ℝ) := by
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

private theorem checkerboardRayWeight_measurable {b : ℝ → ℝ} {Y : Ω → ℝ}
    (hb : Measurable b) (hY : Measurable Y) : Measurable (checkerboardRayWeight b Y) := by
  change Measurable (fun z : ℝ × Ω ↦ z.1 ^ 2 * b z.1 * Real.exp (-(z.1 * Y z.2)))
  fun_prop

private theorem checkerboardRayWeight_ae_nonneg (μ : Measure Ω) {b : ℝ → ℝ} (Y : Ω → ℝ)
    (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t) :
    ∀ᵐ z ∂checkerboardRayBase μ, 0 ≤ checkerboardRayWeight b Y z := by
  filter_upwards [checkerboardRayBase_ae_positive μ] with z hz
  exact mul_nonneg (mul_nonneg (sq_nonneg z.1) (hb₀ z.1 hz)) (Real.exp_pos _).le

private theorem checkerboardRayJoint_isFiniteMeasure {μ : Measure Ω} {b : ℝ → ℝ} {Y : Ω → ℝ}
    (hMass : Integrable (checkerboardRayWeight b Y) (checkerboardRayBase μ)) :
    IsFiniteMeasure (checkerboardRayJoint μ b Y) := ⟨by
  rw [checkerboardRayJoint, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_mono fun z ↦ ?_).trans_lt hMass.hasFiniteIntegral
  change ENNReal.ofReal (checkerboardRayWeight b Y z) ≤ ‖checkerboardRayWeight b Y z‖ₑ
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩

private theorem checkerboardRayJoint_integrable {μ : Measure Ω} {b : ℝ → ℝ} {Y : Ω → ℝ}
    (hb : Measurable b) (hY : Measurable Y) (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t) {f : ℝ × Ω → ℝ}
    (hf : Integrable (fun z ↦ f z * checkerboardRayWeight b Y z) (checkerboardRayBase μ)) :
    Integrable f (checkerboardRayJoint μ b Y) := by
  rw [checkerboardRayJoint, integrable_withDensity_iff
    (checkerboardRayWeight_measurable hb hY).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hf.congr ?_
  filter_upwards [checkerboardRayWeight_ae_nonneg μ Y hb₀] with z hz
  rw [ENNReal.toReal_ofReal hz]

private theorem checkerboardRayJoint_integral {μ : Measure Ω} {b : ℝ → ℝ} {Y : Ω → ℝ}
    (hb : Measurable b) (hY : Measurable Y) (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t) (f : ℝ × Ω → ℝ) :
    (∫ z, f z ∂checkerboardRayJoint μ b Y) =
      ∫ z, f z * checkerboardRayWeight b Y z ∂checkerboardRayBase μ := by
  rw [checkerboardRayJoint, integral_withDensity_eq_integral_toReal_smul
    (checkerboardRayWeight_measurable hb hY).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [checkerboardRayWeight_ae_nonneg μ Y hb₀] with z hz
  simp [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_comm]

/-- On the actual joint measure with density `t² exp(-tY) b(t)`, conditioning
on `t` gives the fixed-parameter tilted mean. -/
theorem checkerboardRay_condExp_eq_mean {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t)
    (hMass : Integrable (checkerboardRayWeight b Y) (checkerboardRayBase μ))
    (hFirst : Integrable (fun z : ℝ × Ω ↦ (z.1 * Y z.2) * checkerboardRayWeight b Y z)
      (checkerboardRayBase μ)) :
    let ν := checkerboardRayJoint μ b Y
    ν[(fun z : ℝ × Ω ↦ z.1 * Y z.2) | checkerboardRayParameter Ω] =ᵐ[ν]
      fun z ↦ checkerboardRayMean μ Y z.1 := by
  intro ν
  let τ : Measure ℝ := volume.restrict (Ioi 0)
  let ρ := checkerboardRayBase μ
  let W := checkerboardRayWeight b Y
  let X (z : ℝ × Ω) := z.1 * Y z.2
  let S := checkerboardRayMean μ Y
  let T (z : ℝ × Ω) := S z.1
  have hWa : Measurable W := checkerboardRayWeight_measurable hb hY
  have hW (t : ℝ) (ht : t ∈ Ioi 0) (ω : Ω) : 0 ≤ W (t, ω) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg t) (hb₀ t ht)) (Real.exp_pos _).le
  have hS : Measurable S := measurable_checkerboardRayMean hY
  have hT : Measurable T := hS.comp measurable_fst
  let _ : IsFiniteMeasure ν := checkerboardRayJoint_isFiniteMeasure hMass
  have hWFiber (t : ℝ) (ht : t ∈ Ioi 0) : Integrable (fun ω ↦ W (t, ω)) μ :=
    (checkerboard_integrable_ray_exp hY hY₀ ht.le).const_mul (t ^ 2 * b t)
  have hLocal (t : ℝ) (ht : t ∈ Ioi 0) :
      (∫ ω, T (t, ω) * W (t, ω) ∂μ) = ∫ ω, X (t, ω) * W (t, ω) ∂μ := by
    let a := t ^ 2 * b t
    have hZ : 0 < checkerboardRayMass μ Y t := checkerboardRayMass_pos hY hY₀ ht.le
    have hSZ : S t * checkerboardRayMass μ Y t =
        ∫ ω, (t * Y ω) * Real.exp (-(t * Y ω)) ∂μ :=
      div_mul_cancel₀ _ hZ.ne'
    calc
      _ = a * (S t * checkerboardRayMass μ Y t) := by
        simp only [checkerboardRayMass, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun ω ↦ by dsimp [T, W, checkerboardRayWeight, a]; ring
      _ = _ := by
        rw [hSZ, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun ω ↦ by dsimp [X, W, checkerboardRayWeight, a]; ring
  have hTProd : Integrable (fun z ↦ T z * W z) ρ := by
    have hMeas := (hT.mul hWa).aestronglyMeasurable (μ := ρ)
    apply (integrable_prod_iff hMeas).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact (hWFiber t ht).const_mul (S t)
    · refine hFirst.integral_norm_prod_left.mono' ?_ ?_
      · exact (hT.mul hWa).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have hw t' : 0 ≤ W (t, t') := hW t ht t'
        have hNorm : (∫ ω, ‖T (t, ω) * W (t, ω)‖ ∂μ) =
            ‖∫ ω, T (t, ω) * W (t, ω) ∂μ‖ := by
          simp only [T, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
          rw [integral_const_mul, integral_const_mul, abs_mul,
            abs_of_nonneg (integral_nonneg hw)]
        change ‖∫ ω, ‖T (t, ω) * W (t, ω)‖ ∂μ‖ ≤ ∫ ω, ‖X (t, ω) * W (t, ω)‖ ∂μ
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hNorm, hLocal t ht]
        exact norm_integral_le_integral_norm _
  refine (ae_eq_condExp_of_forall_setIntegral_eq checkerboardRayParameter_le
    (checkerboardRayJoint_integrable hb hY hb₀ hFirst)
    (fun _ _ _ ↦ (checkerboardRayJoint_integrable hb hY hb₀ hTProd).integrableOn) ?_ ?_).symm
  · intro s hs _
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have hCut (f : ℝ × Ω → ℝ) (hf : Integrable (fun z ↦ f z * W z) ρ) :
        (∫ z in Prod.fst ⁻¹' B, f z ∂ν) = ∫ t, B.indicator (fun s ↦ ∫ ω, f (s, ω) * W (s, ω) ∂μ) t ∂τ := by
      have hPre : MeasurableSet (Prod.fst ⁻¹' B : Set (ℝ × Ω)) := measurable_fst hB
      rw [← integral_indicator hPre, checkerboardRayJoint_integral hb hY hb₀]
      have hEq : (fun z ↦ (Prod.fst ⁻¹' B).indicator f z * W z) =
          (Prod.fst ⁻¹' B).indicator (fun z ↦ f z * W z) := by
        funext z
        by_cases hz : z.1 ∈ B <;> simp [Set.indicator, hz]
      rw [hEq]
      change (∫ x, _ ∂τ.prod μ) = _
      rw [integral_prod _ (hf.indicator hPre)]
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ B <;> simp [Set.indicator, ht]
    rw [hCut T hTProd, hCut X hFirst]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    by_cases htB : t ∈ B <;> simp [Set.indicator, htB, hLocal t ht]
  · have hFst : @Measurable (ℝ × Ω) ℝ (checkerboardRayParameter Ω) _ Prod.fst := by
      intro B hB
      exact MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩
    exact (hS.comp hFst).stronglyMeasurable.aestronglyMeasurable

/-- Under the shared-draw joint tilt, `E[tY | t] = -t Z'(t)/Z(t)`. -/
theorem checkerboardRay_condExp_eq_logDeriv {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hYint : Integrable Y μ)
    {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t)
    (hMass : Integrable (checkerboardRayWeight b Y) (checkerboardRayBase μ))
    (hFirst : Integrable (fun z : ℝ × Ω ↦ (z.1 * Y z.2) * checkerboardRayWeight b Y z)
      (checkerboardRayBase μ)) :
    let ν := checkerboardRayJoint μ b Y
    ν[(fun z : ℝ × Ω ↦ z.1 * Y z.2) | checkerboardRayParameter Ω] =ᵐ[ν]
      fun z ↦ -z.1 * deriv (checkerboardRayMass μ Y) z.1 / checkerboardRayMass μ Y z.1 := by
  intro ν
  have hνAc : ν ≪ checkerboardRayBase μ := withDensity_absolutelyContinuous _ _
  filter_upwards [checkerboardRay_condExp_eq_mean hY hY₀ hb hb₀ hMass hFirst,
    hνAc.ae_le (checkerboardRayBase_ae_positive μ)] with z hz ht
  exact hz.trans (checkerboardRayMean_eq_neg_logDeriv hY hY₀ hYint ht)

private theorem checkerboard_radial_fiber_weight_integrable {y : ℝ} (hy : 0 < y)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hb₀ : ∀ t ∈ Ici 0, 0 ≤ b t) (hbB : ∀ t ∈ Ici 0, b t ≤ B) (n : ℕ) :
    IntegrableOn (fun t ↦ t ^ 2 * Real.exp (-(t * y)) * b t * (t * y) ^ n) (Ioi 0) := by
  let f := fun t : ℝ ↦ t ^ (n + 2) * Real.exp (-y * t) * y ^ n
  have hBase : IntegrableOn (fun t : ℝ ↦ t ^ (n + 2) * Real.exp (-y * t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((n + 2 : ℕ) : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) (n + 2)]) zero_lt_one hy
  have hf : IntegrableOn f (Ioi 0) := hBase.mul_const _
  refine (hf.const_mul B).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hb' := hb₀ t ht'.le
  have hfn : 0 ≤ f t := by dsimp only [f]; positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = b t * f t := by
      dsimp only [f]
      rw [show -(t * y) = -y * t by ring, pow_add, mul_pow]
      ring
    _ ≤ B * f t := mul_le_mul_of_nonneg_right (hbB t ht'.le) hfn

/-- Finite mass of the original joint ray weight suffices for the
scaled first moment and the radical bound. The fixed-ray Gamma
certificate controls the integral of the radical by the mass before
integrating over the underlying draws. -/
private theorem checkerboard_radial_sqrt_integral_le_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hYpos : ∀ᵐ ω ∂μ, 0 < Y ω)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hanti : AntitoneOn b (Ici 0))
    (hb₀ : ∀ t ∈ Ici 0, 0 ≤ b t) (hbB : ∀ t ∈ Ici 0, b t ≤ B) :
    let ρ := (volume.restrict (Ioi (0 : ℝ))).prod μ
    let u := fun z : ℝ × Ω ↦ z.1 * Y z.2
    let w := fun z : ℝ × Ω ↦ z.1 ^ 2 * Real.exp (-(u z)) * b z.1
    Integrable w ρ →
      Integrable (fun z ↦ w z * u z) ρ ∧
      Integrable (fun z ↦ w z * Real.sqrt ((u z) ^ 2 + 4)) ρ ∧
      (∫ z, w z * Real.sqrt ((u z) ^ 2 + 4) ∂ρ) ≤ (373 / 100 : ℝ) * ∫ z, w z ∂ρ := by
  intro ρ u w hw
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (z : ℝ × Ω) := w z * Real.sqrt ((u z) ^ 2 + 4)
  have hF : Measurable F := by fun_prop
  have ht : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi
  have hwu (z : ℝ × Ω) (hz : 0 < z.1) (hy : 0 < Y z.2) :
      0 ≤ w z ∧ 0 ≤ u z := by
    have hb' := hb₀ z.1 hz.le
    exact ⟨by dsimp only [w]; positivity, mul_nonneg hz.le hy.le⟩
  have hRadical (z : ℝ × Ω) (hz : 0 < z.1) (hy : 0 < Y z.2) :
      ‖F z‖ ≤ w z * u z + w z * 2 := by
    obtain ⟨hw', hu⟩ := hwu z hz hy
    have hroot : Real.sqrt ((u z) ^ 2 + 4) ≤ u z + 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hu]⟩
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg hw' (Real.sqrt_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hroot hw').trans_eq (mul_add ..)
  have hFiber : ∀ᵐ ω ∂μ, Integrable (fun t ↦ F (t, ω)) ν := by
    filter_upwards [hYpos] with ω hω
    have hw0 : Integrable (fun t ↦ w (t, ω)) ν := by
      simpa only [w, u, ν, IntegrableOn, pow_zero, mul_one] using checkerboard_radial_fiber_weight_integrable hω hb hb₀ hbB 0
    have hw1 : Integrable (fun t ↦ w (t, ω) * u (t, ω)) ν := by
      simpa only [w, u, ν, IntegrableOn, pow_one] using checkerboard_radial_fiber_weight_integrable hω hb hb₀ hbB 1
    refine (hw1.add (hw0.mul_const 2)).mono'
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact ht.mono fun t ht' ↦ hRadical (t, ω) ht' hω
  have hFixed : ∀ᵐ ω ∂μ, (∫ t, F (t, ω) ∂ν) ≤ (373 / 100 : ℝ) * ∫ t, w (t, ω) ∂ν := by
    filter_upwards [hYpos] with ω hω
    simpa only [F, w, u, mul_comm, mul_left_comm, mul_assoc] using
      checkerboard_laplaceRay_sqrt_antitone_tilt_le hω hb hanti hb₀ hbB
  have hNorm : Integrable (fun ω ↦ ∫ t, ‖F (t, ω)‖ ∂ν) μ := by
    refine (hw.integral_prod_right.const_mul (373 / 100 : ℝ)).mono'
      hF.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hYpos, hFixed] with ω hω hle
    have hEq : (∫ t, ‖F (t, ω)‖ ∂ν) = ∫ t, F (t, ω) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ht] with t ht'
      exact Real.norm_of_nonneg (mul_nonneg (hwu (t, ω) ht' hω).1 (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ norm_nonneg (F (t, ω))), hEq]
    exact hle
  have hInt : Integrable F ρ := (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨hFiber, hNorm⟩
  have hFirst : Integrable (fun z ↦ w z * u z) ρ := by
    refine hInt.mono' (by fun_prop) ?_
    have htProd : ∀ᵐ z ∂ρ, 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae ht
    have hyProd : ∀ᵐ z ∂ρ, 0 < Y z.2 := Measure.quasiMeasurePreserving_snd.ae hYpos
    filter_upwards [htProd, hyProd] with z hz hy
    obtain ⟨hw', hu⟩ := hwu z hz hy
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg hw' hu)]
    apply mul_le_mul_of_nonneg_left _ hw'
    calc
      u z = Real.sqrt (u z ^ 2) := (Real.sqrt_sq hu).symm
      _ ≤ Real.sqrt ((u z) ^ 2 + 4) := Real.sqrt_le_sqrt (by linarith)
  refine ⟨hFirst, hInt, ?_⟩
  change (∫ z, F z ∂ρ) ≤ (373 / 100 : ℝ) * ∫ z, w z ∂ρ
  rw [integral_prod_symm _ hInt, integral_prod_symm _ hw, ← integral_const_mul]
  exact integral_mono_ae hInt.integral_prod_right (hw.integral_prod_right.const_mul _) hFixed


/-- Conditional Jensen followed by the Gamma-ray certificate bounds the
mean radical of the logarithmic derivative by `373/100` times the joint
mass. Finite mass suffices for the first moment needed by Jensen. -/
theorem checkerboardRay_sqrt_logDeriv_integral_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hYpos : ∀ᵐ ω ∂μ, 0 < Y ω) (hYint : Integrable Y μ)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hanti : AntitoneOn b (Ici 0))
    (hb₀ : ∀ t ∈ Ici 0, 0 ≤ b t) (hbB : ∀ t ∈ Ici 0, b t ≤ B)
    (hMass : Integrable (checkerboardRayWeight b Y) (checkerboardRayBase μ)) :
    let ν := checkerboardRayJoint μ b Y
    let R (z : ℝ × Ω) := Real.sqrt
      ((-z.1 * deriv (checkerboardRayMass μ Y) z.1 / checkerboardRayMass μ Y z.1) ^ 2 + 4)
    Integrable R ν ∧ (∫ z, R z ∂ν) ≤ (373 / 100 : ℝ) * ∫ _ : ℝ × Ω, (1 : ℝ) ∂ν := by
  intro ν R
  let X (z : ℝ × Ω) := z.1 * Y z.2
  let f (x : ℝ) := Real.sqrt (x ^ 2 + 4)
  have hb₀' (t : ℝ) (ht : t ∈ Ioi 0) : 0 ≤ b t := hb₀ t ht.le
  have hW_eq : (fun z : ℝ × Ω ↦ z.1 ^ 2 * Real.exp (-(X z)) * b z.1) =
      checkerboardRayWeight b Y := by
    funext z
    dsimp only [checkerboardRayWeight, X]
    ring
  have hWraw : Integrable (fun z : ℝ × Ω ↦ z.1 ^ 2 * Real.exp (-(X z)) * b z.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    rw [hW_eq]
    exact hMass
  obtain ⟨hFirstRaw, _, hUpperRaw⟩ :=
    checkerboard_radial_sqrt_integral_le_of_integrable μ hY hYpos hb hanti hb₀ hbB hWraw
  have hFirst : Integrable (fun z ↦ X z * checkerboardRayWeight b Y z) (checkerboardRayBase μ) := by
    simpa only [checkerboardRayWeight, checkerboardRayBase, X, mul_comm, mul_left_comm, mul_assoc] using hFirstRaw
  have hUpper :
      (∫ z, f (X z) * checkerboardRayWeight b Y z ∂checkerboardRayBase μ) ≤
        (373 / 100 : ℝ) * ∫ z, checkerboardRayWeight b Y z ∂checkerboardRayBase μ := by
    simpa only [checkerboardRayWeight, checkerboardRayBase, X, f, mul_comm, mul_left_comm, mul_assoc] using hUpperRaw
  let _ : IsFiniteMeasure ν := checkerboardRayJoint_isFiniteMeasure hMass
  have hX : Integrable X ν := checkerboardRayJoint_integrable hb hY hb₀' hFirst
  have hCond := checkerboardRay_condExp_eq_logDeriv hY (hYpos.mono fun _ hz ↦ hz.le)
    hYint hb hb₀' hMass hFirst
  have hSqrtCond : (fun z ↦ f ((ν[X | checkerboardRayParameter Ω]) z)) =ᵐ[ν] R := by
    filter_upwards [hCond] with z hz
    exact congrArg f hz
  have hJ : R ≤ᵐ[ν] ν[(fun z ↦ f (X z)) | checkerboardRayParameter Ω] := by
    filter_upwards [hSqrtCond, checkerboard_sqrt_condExp_le checkerboardRayParameter_le hX] with z hz hle
    simpa only [← hz] using hle
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hCondMeas : Measurable (ν[X | checkerboardRayParameter Ω]) :=
    (stronglyMeasurable_condExp.mono checkerboardRayParameter_le).measurable
  have hRmeas : AEStronglyMeasurable R ν :=
    (hf.comp hCondMeas).aestronglyMeasurable.congr hSqrtCond
  have hJint : Integrable ν[(fun z ↦ f (X z)) | checkerboardRayParameter Ω] ν := integrable_condExp
  have hRint : Integrable R ν := by
    refine hJint.mono' hRmeas ?_
    filter_upwards [hJ] with z hz
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hz
  refine ⟨hRint, ?_⟩
  calc
    _ ≤ ∫ z, (ν[(fun z ↦ f (X z)) | checkerboardRayParameter Ω]) z ∂ν := integral_mono_ae hRint hJint hJ
    _ = ∫ z, f (X z) ∂ν := integral_condExp checkerboardRayParameter_le
    _ = ∫ z, f (X z) * checkerboardRayWeight b Y z ∂checkerboardRayBase μ :=
      checkerboardRayJoint_integral hb hY hb₀' _
    _ ≤ (373 / 100 : ℝ) * ∫ z, checkerboardRayWeight b Y z ∂checkerboardRayBase μ := hUpper
    _ = _ := by
      rw [checkerboardRayJoint_integral hb hY hb₀']
      simp only [one_mul]

section Gaussian

open QICLean.ComplexGaussian ProbabilityTheory
open scoped BigOperators ComplexConjugate

variable {I : Type*} [Fintype I]

/-- The combined Gaussian quadratic readout in the eigenbasis of the ray
coefficient. All its coordinates are evaluated on the same sample. -/
def checkerboardGaussianRayReadout (eigenvalue : I → ℝ) (g : Sample I) : ℝ :=
  ∑ i, eigenvalue i * ‖coordinate i g‖ ^ 2

theorem checkerboardGaussianRayReadout_measurable (eigenvalue : I → ℝ) :
    Measurable (checkerboardGaussianRayReadout eigenvalue) := by
  have hCoordinate (i : I) : Measurable (coordinate i : Sample I → ℂ) := by
    change Measurable (fun g ↦ coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  change Measurable (fun g : Sample I ↦ ∑ i, eigenvalue i * ‖coordinate i g‖ ^ 2)
  fun_prop

private theorem checkerboardGaussianRayReadout_nonneg {eigenvalue : I → ℝ}
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (g : Sample I) :
    0 ≤ checkerboardGaussianRayReadout eigenvalue g :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (heigenvalue i) (sq_nonneg _)

theorem checkerboardGaussianRayReadout_ae_pos {eigenvalue : I → ℝ}
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (hpositive : ∃ i, 0 < eigenvalue i) :
    ∀ᵐ g ∂law I, 0 < checkerboardGaussianRayReadout eigenvalue g := by
  obtain ⟨i, hi⟩ := hpositive
  have hMeas : Measurable (fun g : Sample I ↦ g (i, 0)) :=
    (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _)
  have hRealSet : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  have hCoordinate : ∀ᵐ g ∂law I, g (i, 0) ≠ 0 := by
    change ∀ᵐ g ∂law I, g (i, 0) ∈ {x : ℝ | x ≠ 0}
    rw [law, ← map_pi_eq_stdGaussian,
      ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable (hRealSet.preimage hMeas)]
    let μ : Measure ((I × Fin 2) → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
    change ∀ᵐ y ∂μ, y (i, 0) ∈ {x : ℝ | x ≠ 0}
    have hEval := measurePreserving_eval (fun _ : I × Fin 2 ↦ gaussianReal 0 1) (i, 0)
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply (ae_map_iff hEval.aemeasurable hRealSet).mp
    rw [hEval.map_eq]
    exact (gaussianReal 0 1).ae_ne 0
  filter_upwards [hCoordinate] with g hg
  have hSq : 0 < ‖coordinate i g‖ ^ 2 := by
    rw [norm_coordinate_sq]
    have h0 : 0 < g (i, 0) ^ 2 := sq_pos_of_ne_zero hg
    positivity
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (heigenvalue j) (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos hi hSq⟩

private theorem checkerboardGaussianRayReadout_integrable (eigenvalue : I → ℝ) :
    Integrable (checkerboardGaussianRayReadout eigenvalue) (law I) := by
  change Integrable (fun g : Sample I ↦ ∑ i, eigenvalue i * ‖coordinate i g‖ ^ 2) (law I)
  refine integrable_finsetSum _ fun i _ ↦ Integrable.const_mul ?_ _
  simpa only [norm_mul, Complex.norm_conj, pow_two] using
    ((memLp_coordinate_mul_conj i i).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).norm

/-- The determinant denominator written as the product over the eigenbasis. -/
def checkerboardGaussianRayNormalizer (eigenvalue : I → ℝ) (t : ℝ) : ℝ :=
  ∏ i, (1 + t * eigenvalue i)⁻¹

/-- The normalizer of the combined ray is the Gaussian determinant factor. -/
theorem checkerboardGaussianRayMass_eq {eigenvalue : I → ℝ}
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) {t : ℝ} (ht : 0 ≤ t) :
    checkerboardRayMass (law I) (checkerboardGaussianRayReadout eigenvalue) t =
      checkerboardGaussianRayNormalizer eigenvalue t :=
  PEPSProofs.deletion_laplace_normalizer eigenvalue heigenvalue ht

private theorem checkerboardGaussianRayMass_eventuallyEq {eigenvalue : I → ℝ}
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) {t : ℝ} (ht : 0 < t) :
    checkerboardRayMass (law I) (checkerboardGaussianRayReadout eigenvalue) =ᶠ[𝓝 t]
      checkerboardGaussianRayNormalizer eigenvalue :=
  (eventually_gt_nhds ht).mono fun _ hu ↦ checkerboardGaussianRayMass_eq heigenvalue hu.le

/-- The conditional mean of `tY` when the readout is evaluated on the
actual finite Gaussian sample, with the determinant normalizer. -/
theorem checkerboardGaussianRay_condExp_eq_normalizerLogDeriv {eigenvalue : I → ℝ}
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : ∀ t ∈ Ioi 0, 0 ≤ b t)
    (hMass : Integrable (checkerboardRayWeight b (checkerboardGaussianRayReadout eigenvalue))
      (checkerboardRayBase (law I)))
    (hFirst : Integrable (fun z : ℝ × Sample I ↦
      (z.1 * checkerboardGaussianRayReadout eigenvalue z.2) *
        checkerboardRayWeight b (checkerboardGaussianRayReadout eigenvalue) z)
      (checkerboardRayBase (law I))) :
    let ν := checkerboardRayJoint (law I) b (checkerboardGaussianRayReadout eigenvalue)
    ν[(fun z : ℝ × Sample I ↦ z.1 * checkerboardGaussianRayReadout eigenvalue z.2) |
      checkerboardRayParameter (Sample I)] =ᵐ[ν]
      fun z ↦ -z.1 * deriv (checkerboardGaussianRayNormalizer eigenvalue) z.1 /
        checkerboardGaussianRayNormalizer eigenvalue z.1 := by
  intro ν
  have hνAc : ν ≪ checkerboardRayBase (law I) := withDensity_absolutelyContinuous _ _
  filter_upwards [checkerboardRay_condExp_eq_logDeriv
    (checkerboardGaussianRayReadout_measurable eigenvalue)
    (ae_of_all _ (checkerboardGaussianRayReadout_nonneg heigenvalue))
    (checkerboardGaussianRayReadout_integrable eigenvalue) hb hb₀ hMass hFirst,
    hνAc.ae_le (checkerboardRayBase_ae_positive (law I))] with z hz ht
  rw [hz, (checkerboardGaussianRayMass_eventuallyEq heigenvalue ht).deriv_eq,
    checkerboardGaussianRayMass_eq heigenvalue ht.le]

/-- The signed comparison on a fixed Gaussian ray has the `373/100`
radical bound with the determinant normalizer. Only finite joint mass
is required, even when an inverse-cube moment is unavailable. -/
theorem checkerboardGaussianRay_sqrt_normalizerLogDeriv_integral_le {eigenvalue : I → ℝ}
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i) (hpositive : ∃ i, 0 < eigenvalue i)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hanti : AntitoneOn b (Ici 0))
    (hb₀ : ∀ t ∈ Ici 0, 0 ≤ b t) (hbB : ∀ t ∈ Ici 0, b t ≤ B)
    (hMass : Integrable (checkerboardRayWeight b (checkerboardGaussianRayReadout eigenvalue))
      (checkerboardRayBase (law I))) :
    let ν := checkerboardRayJoint (law I) b (checkerboardGaussianRayReadout eigenvalue)
    let R (z : ℝ × Sample I) := Real.sqrt
      ((-z.1 * deriv (checkerboardGaussianRayNormalizer eigenvalue) z.1 /
        checkerboardGaussianRayNormalizer eigenvalue z.1) ^ 2 + 4)
    Integrable R ν ∧ (∫ z, R z ∂ν) ≤ (373 / 100 : ℝ) * ∫ _ : ℝ × Sample I, (1 : ℝ) ∂ν := by
  intro ν R
  let Y := checkerboardGaussianRayReadout eigenvalue
  let Z := checkerboardRayMass (law I) Y
  let G (z : ℝ × Sample I) := Real.sqrt ((-z.1 * deriv Z z.1 / Z z.1) ^ 2 + 4)
  have hνAc : ν ≪ checkerboardRayBase (law I) := withDensity_absolutelyContinuous _ _
  have hEq : G =ᵐ[ν] R := by
    filter_upwards [hνAc.ae_le (checkerboardRayBase_ae_positive (law I))] with z ht
    dsimp only [G, R, Z, Y]
    rw [(checkerboardGaussianRayMass_eventuallyEq heigenvalue ht).deriv_eq,
      checkerboardGaussianRayMass_eq heigenvalue ht.le]
  obtain ⟨hInt, hBound⟩ := checkerboardRay_sqrt_logDeriv_integral_le
    (checkerboardGaussianRayReadout_measurable eigenvalue)
    (checkerboardGaussianRayReadout_ae_pos heigenvalue hpositive)
    (checkerboardGaussianRayReadout_integrable eigenvalue) hb hanti hb₀ hbB hMass
  exact ⟨hInt.congr hEq, (integral_congr_ae hEq.symm).trans_le hBound⟩


end Gaussian

end PEPSProofs.ReadoutBorn
