import PEPSProofs.CheckerboardRayCoordinates
import PEPSProofs.CheckerboardRaySpectrum

/-! Integration of radial bounds over the two Laplace directions. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The fixed-direction Laplace integral, including the positive coordinate density. -/
def checkerboardLaplaceRayLIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : (ℝ × ℝ × ℝ) × Ω → ℝ≥0∞) (s u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (t ^ 2 * (1 - s)) *
    F ((t * s, t * (1 - s) * u, t * (1 - s) * (1 - u)), ω) ∂μ

private theorem measurable_checkerboardLaplaceRayLIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {F : (ℝ × ℝ × ℝ) × Ω → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun angle : ℝ × ℝ ↦ checkerboardLaplaceRayLIntegral μ F angle.1 angle.2) := by
  have hJoint : Measurable (fun v : ((ℝ × ℝ) × ℝ) × Ω ↦
    ENNReal.ofReal (v.1.2 ^ 2 * (1 - v.1.1.1)) * F ((v.1.2 * v.1.1.1,
      v.1.2 * (1 - v.1.1.1) * v.1.1.2, v.1.2 * (1 - v.1.1.1) * (1 - v.1.1.2)), v.2)) := by
    fun_prop
  exact hJoint.lintegral_prod_right'.lintegral_prod_right'

/-- The positive reference kernel that cancels the third inverse denominator. -/
def checkerboardLaplaceReferenceKernel {Ω : Type*} (z z₀ z' : Ω → ℝ)
    (v : (ℝ × ℝ × ℝ) × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (z' v.2 * Real.exp (-(v.1.1 * z v.2 + v.1.2.1 * z₀ v.2 + v.1.2.2 * z' v.2)))

private theorem measurable_checkerboardLaplaceReferenceKernel {Ω : Type*} [MeasurableSpace Ω]
    {z z₀ z' : Ω → ℝ} (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z') :
    Measurable (checkerboardLaplaceReferenceKernel z z₀ z') := by
  unfold checkerboardLaplaceReferenceKernel
  fun_prop

set_option maxHeartbeats 400000 in
/-- A common upper bound for every radial integral yields the same constant
against the exact mixed inverse mass after integrating both directions. -/
theorem checkerboard_lintegral_le_mixed_inverse_of_ray_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {F : (ℝ × ℝ × ℝ) × Ω → ℝ≥0∞} (hF : Measurable F)
    {z z₀ z' : Ω → ℝ} (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z')
    (hPos : ∀ᵐ ω ∂μ, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω) {K : ℝ≥0∞}
    (hBound : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      checkerboardLaplaceRayLIntegral μ F s u ≤
        K * checkerboardLaplaceRayLIntegral μ (checkerboardLaplaceReferenceKernel z z₀ z') s u) :
    (∫⁻ v, F v ∂checkerboardLaplaceTripleMeasure.prod μ) ≤
      K * ∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂μ := by
  let R := checkerboardLaplaceReferenceKernel z z₀ z'
  let m (s u : ℝ) := checkerboardLaplaceRayLIntegral μ R s u
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  have hR : Measurable R := measurable_checkerboardLaplaceReferenceKernel hmz hmz₀ hmz'
  have hm : Measurable (Function.uncurry m) := measurable_checkerboardLaplaceRayLIntegral μ hR
  have hmInner (s : ℝ) : Measurable (m s) := hm.comp (measurable_const.prodMk measurable_id)
  have hmOuter : Measurable (fun s ↦ ∫⁻ u, m s u ∂ν) := hm.lintegral_prod_right
  calc
    _ = ∫⁻ s, ∫⁻ u, checkerboardLaplaceRayLIntegral μ F s u ∂ν ∂ν :=
      checkerboard_lintegral_three_ray_coordinates_with μ hF
    _ ≤ ∫⁻ s, ∫⁻ u, K * m s u ∂ν ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0 : ℝ) 1)] with s hs
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0 : ℝ) 1)] with u hu
      exact hBound s hs u hu
    _ = ∫⁻ s, K * (∫⁻ u, m s u ∂ν) ∂ν := by
      apply lintegral_congr
      intro s
      exact lintegral_const_mul K (hmInner s)
    _ = K * ∫⁻ s, ∫⁻ u, m s u ∂ν ∂ν := lintegral_const_mul K hmOuter
    _ = K * ∫⁻ v, R v ∂checkerboardLaplaceTripleMeasure.prod μ := by
      rw [checkerboard_lintegral_three_ray_coordinates_with μ hR]
      rfl
    _ = _ := congrArg (K * ·) (checkerboard_mixed_laplace_mass μ hmz hmz₀ hmz' hPos)

/-- A finite directional bound on the absolute values makes the signed
kernel integrable and bounds its absolute integral by the mixed inverse mass. -/
theorem checkerboard_signed_laplace_integral_le_mixed_inverse {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {F : (ℝ × ℝ × ℝ) × Ω → ℝ} (hF : Measurable F)
    {z z₀ z' : Ω → ℝ} (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z')
    (hPos : ∀ᵐ ω ∂μ, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω)
    (hMass : (∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂μ) ≠ ∞) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hBound : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      checkerboardLaplaceRayLIntegral μ (fun v ↦ ENNReal.ofReal |F v|) s u ≤
        K * checkerboardLaplaceRayLIntegral μ (checkerboardLaplaceReferenceKernel z z₀ z') s u) :
    Integrable F (checkerboardLaplaceTripleMeasure.prod μ) ∧
      |∫ v, F v ∂checkerboardLaplaceTripleMeasure.prod μ| ≤
        K.toReal * ∫ ω, (z ω * z₀ ω)⁻¹ ∂μ := by
  let ν := checkerboardLaplaceTripleMeasure.prod μ
  let r (ω : Ω) := (z ω * z₀ ω)⁻¹
  have hUpper : (∫⁻ v, ENNReal.ofReal |F v| ∂ν) ≤ K * ∫⁻ ω, ENNReal.ofReal (r ω) ∂μ :=
    checkerboard_lintegral_le_mixed_inverse_of_ray_bounds μ (by fun_prop) hmz hmz₀ hmz' hPos hBound
  have hr : Measurable r := by dsimp only [r]; fun_prop
  have hPosR : ∀ᵐ ω ∂μ, 0 ≤ r ω :=
    hPos.mono fun _ hω ↦ inv_nonneg.mpr (mul_nonneg hω.1.le hω.2.1.le)
  have hIntR : Integrable r μ :=
    ⟨hr.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hPosR).2 (lt_top_iff_ne_top.mpr hMass)⟩
  have hIntF : Integrable F ν := by
    refine ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_norm F).2 ?_⟩
    simp only [Real.norm_eq_abs]
    exact hUpper.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK) (lt_top_iff_ne_top.mpr hMass))
  refine ⟨hIntF, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hIntF.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hIntR hPosR] at hUpper
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) hUpper
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hPosR)] at hReal
  have hAbs := norm_integral_le_integral_norm (μ := ν) F
  simpa only [Real.norm_eq_abs] using hAbs.trans hReal

/-- The combined denominator along a ray of positive Laplace coordinates. -/
def checkerboardLaplaceRayReadout {Ω : Type*} (z z₀ z' : Ω → ℝ) (s u : ℝ) (ω : Ω) : ℝ :=
  s * z ω + (1 - s) * (u * z₀ ω + (1 - u) * z' ω)

/-- The exact fixed-direction reference mass in terms of the unnormalized
Gaussian tilted mean, or any other real tilted mean for the same readouts. -/
theorem checkerboard_ray_reference_lintegral_eq_tilted_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {z z₀ z' : Ω → ℝ} (hmz : Measurable z) (hmz₀ : Measurable z₀)
    (hmz' : Measurable z') (hz' : Integrable z' μ)
    (hPos : ∀ᵐ ω ∂μ, 0 ≤ z ω ∧ 0 ≤ z₀ ω ∧ 0 ≤ z' ω)
    {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) {b : ℝ → ℝ}
    (hMean : ∀ t : ℝ, 0 < t →
      (∫ ω, z' ω * Real.exp (-(t * checkerboardLaplaceRayReadout z z₀ z' s u ω)) ∂μ) = b t) :
    checkerboardLaplaceRayLIntegral μ (checkerboardLaplaceReferenceKernel z z₀ z') s u =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * (1 - s) * b t) := by
  let Y := checkerboardLaplaceRayReadout z z₀ z' s u
  have hY : Measurable Y := by
    change Measurable (fun ω ↦ s * z ω + (1 - s) * (u * z₀ ω + (1 - u) * z' ω))
    fun_prop
  have hs₀ : 0 ≤ s := hs.1.le
  have hs₁ : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
  have hu₀ : 0 ≤ u := hu.1.le
  have hu₁ : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  have hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω := by
    filter_upwards [hPos] with ω hω
    rcases hω with ⟨hz, hz₀, hz'⟩
    dsimp only [Y, checkerboardLaplaceRayReadout]
    positivity
  unfold checkerboardLaplaceRayLIntegral
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 ≤ t := ht.le
  let f (ω : Ω) := z' ω * Real.exp (-(t * Y ω))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hPosF : ∀ᵐ ω ∂μ, 0 ≤ f ω := hPos.mono fun _ hw ↦ mul_nonneg hw.2.2 (Real.exp_nonneg _)
  have hIntF : Integrable f μ := by
    refine hz'.mono' hf.aestronglyMeasurable ?_
    filter_upwards [hY₀, hPos, hPosF] with ω hYω hω hfω
    rw [Real.norm_of_nonneg hfω]
    exact mul_le_of_le_one_right hω.2.2 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht₀ hYω)))
  have hEq (ω : Ω) : checkerboardLaplaceReferenceKernel z z₀ z'
      ((t * s, t * (1 - s) * u, t * (1 - s) * (1 - u)), ω) = ENNReal.ofReal (f ω) := by
    dsimp only [checkerboardLaplaceReferenceKernel, f, Y, checkerboardLaplaceRayReadout]
    congr 3
    ring
  simp_rw [hEq]
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hIntF hPosF,
    hMean t ht, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hs₁)]

section Gaussian

open QICLean.ComplexGaussian
open scoped ComplexConjugate

/-- Along a fixed mixed Gaussian ray, the reference mass uses the whitened
reference trace times the determinant normalizer. -/
theorem checkerboard_gaussian_ray_reference_lintegral_eq_whitened_trace {I : Type*} [Fintype I]
    [DecidableEq I] (eigenvalue : I → ℝ) (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (A : I × I → ℂ) {z z₀ : Sample I → ℝ} (hmz : Measurable z) (hmz₀ : Measurable z₀)
    {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hPos : ∀ᵐ g ∂law I, 0 ≤ z g ∧ 0 ≤ z₀ g ∧ 0 ≤ (deletionRawQuadratic A g).re)
    (hCombined : checkerboardLaplaceRayReadout z z₀ (fun g ↦ (deletionRawQuadratic A g).re) s u =
      checkerboardGaussianRayReadout eigenvalue) :
    checkerboardLaplaceRayLIntegral (law I)
      (checkerboardLaplaceReferenceKernel z z₀ (fun g ↦ (deletionRawQuadratic A g).re)) s u =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 * (1 - s) *
        (checkerboardGaussianRayNormalizer eigenvalue t *
          checkerboardRayWhitenedTrace eigenvalue (fun i ↦ (A (i, i)).re) t)) := by
  have hCoord (i : I) : Measurable (coordinate i : Sample I → ℂ) := by
    change Measurable (fun g ↦ coordinate i g)
    simp only [coordinate_apply]
    fun_prop
  have hmz' : Measurable (fun g ↦ (deletionRawQuadratic A g).re) := by
    unfold deletionRawQuadratic
    fun_prop
  have hRaw : Integrable (deletionRawQuadratic A) (law I) := by
    unfold deletionRawQuadratic
    exact integrable_finsetSum _ fun a _ ↦
      ((memLp_coordinate_mul_conj a.1 a.2).integrable one_le_two).const_mul (A a)
  have hz' : Integrable (fun g ↦ (deletionRawQuadratic A g).re) (law I) :=
    Complex.reCLM.integrable_comp hRaw
  apply checkerboard_ray_reference_lintegral_eq_tilted_mean (law I) hmz hmz₀ hmz' hz' hPos hs hu
  intro t ht
  rw [hCombined]
  simpa only [mul_comm] using checkerboardRay_referenceMean eigenvalue heigenvalue A ht.le

end Gaussian

end PEPSProofs.ReadoutBorn
