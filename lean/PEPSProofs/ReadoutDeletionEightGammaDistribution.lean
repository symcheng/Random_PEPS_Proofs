import PEPSProofs.ReadoutDeletionEightGammaLaw
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.ComplexMGF

/-! The norm-squared of an actual complex Gaussian column is Gamma
distributed. This allows the radial variables in the dimer bound to
use the same exact Gaussian law as the network model. -/

open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian Set Filter Complex Real
open scoped ENNReal Topology

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem columnEnergy_mgf_of_lt_one (p : ℕ) {t : ℝ} (ht : t < 1) :
    mgf (gaussianColumnEnergy : Sample (Fin p) → ℝ) (law (Fin p)) t = ((1 - t) ^ p)⁻¹ := by
  unfold mgf
  have he (x : Sample (Fin p)) : t * gaussianColumnEnergy x = ∑ i : Fin p, t * ‖coordinate i x‖ ^ 2 := by
    rw [gaussianColumnEnergy, Finset.mul_sum]
  simp_rw [he]
  rw [integral_exp_sum_mul_norm_coordinate_sq _ (fun _ ↦ ht), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow]

private theorem gamma_one_mgf_of_lt_one {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : t < 1) :
    mgf id (gammaMeasure p 1) t = ((1 - t) ^ p)⁻¹ := by
  let r := 1 - t
  have hr : 0 < r := sub_pos.mpr ht
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hScale : 0 ≤ ((1 - t) ^ p : ℝ)⁻¹ := by positivity
  have hPDF (x : ℝ) :
      gammaPDF (p : ℝ) 1 x * ENNReal.ofReal (Real.exp (t * x)) =
        ENNReal.ofReal (((1 - t) ^ p)⁻¹) * gammaPDF (p : ℝ) r x := by
    by_cases hx : 0 ≤ x
    · have hNonneg : 0 ≤ (1 : ℝ) ^ (p : ℝ) / Real.Gamma p * x ^ ((p : ℝ) - 1) * Real.exp (-(1 * x)) := by
        positivity [Real.Gamma_pos_of_pos hp']
      rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul hNonneg,
        ← ENNReal.ofReal_mul hScale]
      congr 1
      rw [Real.one_rpow, Real.rpow_natCast]
      have he : -(1 * x) + t * x = -(r * x) := by unfold r; ring
      rw [mul_assoc, ← Real.exp_add, he]
      have hRn : (r ^ p : ℝ) ≠ 0 := (pow_pos hr _).ne'
      unfold r at hRn ⊢
      field_simp
    · rw [gammaPDF_of_neg (lt_of_not_ge hx), gammaPDF_of_neg (lt_of_not_ge hx), zero_mul, mul_zero]
  have hLiv : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂gammaMeasure p 1 =
      ENNReal.ofReal (((1 - t) ^ p)⁻¹) := by
    unfold gammaMeasure
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x))) := by fun_prop
    have hm₀ : Measurable (gammaPDF p 1) := (measurable_gammaPDFReal p 1).ennreal_ofReal
    have hmr : Measurable (gammaPDF p r) := (measurable_gammaPDFReal p r).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul volume hm₀ hm]
    simp only [Pi.mul_apply, hPDF]
    rw [lintegral_const_mul _ hmr,
      lintegral_gammaPDF_eq_one hp' hr, mul_one]
  unfold mgf
  have hm : Measurable (fun x : ℝ ↦ Real.exp (t * x)) := by fun_prop
  change (∫ x, Real.exp (t * x) ∂gammaMeasure p 1) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hm.aestronglyMeasurable]
  change (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂gammaMeasure p 1).toReal = _
  rw [hLiv, ENNReal.toReal_ofReal hScale]

private theorem mgf_zero_of_gamma_growth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} (hX : 0 ≤ᵐ[μ] X) (p : ℕ) (hp : 0 < p)
    (hMGF : ∀ t : ℝ, t < 1 → mgf X μ t = ((1 - t) ^ p)⁻¹) {t : ℝ} (ht : 1 ≤ t) :
    mgf X μ t = 0 := by
  by_contra hn
  have hi : Integrable (fun x ↦ Real.exp (t * X x)) μ := by
    by_contra h'
    exact hn (integral_undef h')
  let M := mgf X μ t
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let r := 1 - (M + 1)⁻¹
  have hR : r < 1 := by unfold r; linarith [inv_pos.mpr (by positivity : 0 < M + 1)]
  have hLe : mgf X μ r ≤ M := by
    unfold mgf M
    apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hi
    filter_upwards [hX] with x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hR.le.trans ht) hx)
  rw [hMGF _ hR] at hLe
  have hrec : 1 - r = (M + 1)⁻¹ := by unfold r; ring
  rw [hrec, inv_pow, inv_inv] at hLe
  have hpow : M + 1 ≤ (M + 1) ^ p := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ M + 1 by linarith) hp
  linarith

private theorem gamma_one_nonneg (p : ℕ) : ∀ᵐ x ∂gammaMeasure p 1, 0 ≤ x := by
  unfold gammaMeasure
  have hm : Measurable (gammaPDF p 1) := (measurable_gammaPDFReal p 1).ennreal_ofReal
  rw [ae_withDensity_iff hm]
  exact ae_of_all _ fun x h ↦ by
    by_contra! hx
    exact h (gammaPDF_of_neg hx)

/-- The actual law of a complex Gaussian column energy is the
unit-rate Gamma law of shape equal to the number of registers. -/
theorem gaussianColumnEnergy_measurePreserving_gamma {p : ℕ} (hp : 0 < p) :
    MeasurePreserving (gaussianColumnEnergy : Sample (Fin p) → ℝ) (law (Fin p)) (gammaMeasure p 1) := by
  let X : Sample (Fin p) → ℝ := gaussianColumnEnergy
  let μ := law (Fin p)
  let ν := gammaMeasure (p : ℝ) 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure (by exact_mod_cast hp) zero_lt_one
  have hXm : Measurable X := by
    unfold X gaussianColumnEnergy
    simp_rw [norm_coordinate_sq]
    fun_prop
  have hXpos : 0 ≤ᵐ[μ] X := (gaussianColumnEnergy_ae_pos hp).mono fun _ hx ↦ hx.le
  have hMGF : mgf X μ = mgf id ν := by
    funext t
    by_cases ht : t < 1
    · exact (columnEnergy_mgf_of_lt_one p ht).trans (gamma_one_mgf_of_lt_one hp ht).symm
    · rw [mgf_zero_of_gamma_growth μ hXpos p hp (fun _ hs ↦ columnEnergy_mgf_of_lt_one p hs) (le_of_not_gt ht),
        mgf_zero_of_gamma_growth ν (X := id) (gamma_one_nonneg p) p hp
          (fun _ hs ↦ gamma_one_mgf_of_lt_one hp hs) (le_of_not_gt ht)]
  have hInt : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    refine (interior_mono (show Iio (1 : ℝ) ⊆ integrableExpSet X μ from ?_)) ?_
    · intro t ht
      change Integrable (fun x ↦ Real.exp (t * X x)) μ
      simp_rw [show ∀ x : Sample (Fin p), t * X x = ∑ i : Fin p, t * ‖coordinate i x‖ ^ 2 by
        intro x; dsimp only [X]; rw [gaussianColumnEnergy, Finset.mul_sum]]
      exact integrable_exp_sum_mul_norm_coordinate_sq _ (fun _ ↦ ht)
    · rw [(isOpen_Iio : IsOpen (Iio (1 : ℝ))).interior_eq]
      exact (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨hXm, ?_⟩
  have hEq := eqOn_complexMGF_of_mgf hMGF
  have hInner (x : ℝ) (hx : x ≠ 0) : innerₗ ℝ x ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨x, inner_self_ne_zero.mpr hx⟩
  have h_cont : Continuous fun p : ℝ × ℝ ↦ innerₗ ℝ p.1 p.2 := continuous_inner
  apply MeasureTheory.ext_of_integral_char_eq continuous_probChar probChar_ne_one hInner h_cont
  intro w
  have hChar := hEq (show (Multiplicative.toAdd w * I).re ∈ interior (integrableExpSet X μ) by simpa using hInt)
  simp_rw [complexMGF, mul_assoc, mul_comm I, ← mul_assoc] at hChar
  simp only [BoundedContinuousFunction.char_apply, innerₗ_apply_apply, RCLike.inner_apply,
    conj_trivial, probChar_apply, ofReal_mul]
  rwa [integral_map hXm.aemeasurable (by fun_prop)]

end PEPSProofs.ReadoutBorn
