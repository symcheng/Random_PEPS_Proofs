import PEPSProofs.GaussianLogProbe
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Inverse fourth moments for actual Gaussian column norms. -/

open MeasureTheory QICLean.ComplexGaussian Set
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem shifted_power_integral {s : ℝ} (hs : s < -1) :
    (∫ t in Ioi (0 : ℝ), (1 + t) ^ s) = (-(s + 1))⁻¹ := by
  let e := MeasurableEquiv.addLeft (1 : ℝ)
  have h_map : Measure.map e volume = volume := map_add_left_eq_self _ _
  have h_pre : e ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by
    ext t
    change (1 < 1 + t) ↔ 0 < t
    constructor <;> intro h <;> linarith
  have h := setIntegral_map_equiv (μ := volume) e (fun t : ℝ ↦ t ^ s) (Ioi 1)
  rw [h_map, h_pre] at h
  calc
    _ = ∫ t in Ioi (1 : ℝ), t ^ s := h.symm
    _ = _ := by rw [integral_Ioi_rpow_of_lt hs zero_lt_one, Real.one_rpow, inv_neg, neg_div, one_div]

private theorem halfline_fourth_transform {p : ℝ} (hp : 4 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 3 / 6 * (1 + t) ^ (-p))) =
      ENNReal.ofReal ((p - 1) * (p - 2) * (p - 3) * (p - 4))⁻¹ := by
  let g (k : ℝ) (t : ℝ) := (1 + t) ^ (k - p)
  have hg (k : ℝ) (hk : k ≤ 3) : IntegrableOn (g k) (Ioi (0 : ℝ)) := by
    simpa only [g, add_comm (1 : ℝ)] using
      integrableOn_add_rpow_Ioi_of_lt (show k - p < -1 by linarith) (show -(1 : ℝ) < 0 by norm_num)
  have heq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      t ^ 3 / 6 * (1 + t) ^ (-p) = (g 3 t - 3 * g 2 t + 3 * g 1 t - g 0 t) / 6 := by
    have hpos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
    simp only [g, sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, Real.rpow_zero,
      Real.rpow_ofNat]
    ring
  have h_eq_ae : (fun t : ℝ ↦ t ^ 3 / 6 * (1 + t) ^ (-p)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t ↦ (g 3 t - 3 * g 2 t + 3 * g 1 t - g 0 t) / 6) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono heq
  have h3 := hg 3 le_rfl
  have h2 := (hg 2 (by norm_num)).const_mul 3
  have h1 := (hg 1 (by norm_num)).const_mul 3
  have h0 := hg 0 (by norm_num)
  have hcomb := (((h3.sub h2).add h1).sub h0).div_const 6
  have h_integrable := hcomb.congr h_eq_ae.symm
  have h_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      (fun t : ℝ ↦ t ^ 3 / 6 * (1 + t) ^ (-p)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht0 := mem_Ioi.mp ht
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h_integrable h_nn, integral_congr_ae h_eq_ae]
  congr 1
  have h32 : IntegrableOn (fun t ↦ g 3 t - 3 * g 2 t) (Ioi (0 : ℝ)) := h3.sub h2
  have h321 : IntegrableOn (fun t ↦ g 3 t - 3 * g 2 t + 3 * g 1 t) (Ioi (0 : ℝ)) := h32.add h1
  rw [integral_div, integral_sub h321 h0, integral_add h32 h1,
    integral_sub h3 h2, integral_const_mul, integral_const_mul]
  simp only [g]
  rw [shifted_power_integral (by linarith : 3 - p < -1), shifted_power_integral (by linarith : 2 - p < -1),
    shifted_power_integral (by linarith : 1 - p < -1), shifted_power_integral (by linarith : 0 - p < -1)]
  simp_rw [show -(3 - p + 1) = p - 4 by ring, show -(2 - p + 1) = p - 3 by ring,
    show -(1 - p + 1) = p - 2 by ring, show -(0 - p + 1) = p - 1 by ring]
  field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith,
    show p - 3 ≠ 0 by linarith, show p - 4 ≠ 0 by linarith]
  ring

private theorem fourth_inv_laplace {z : ℝ} (hz : 0 < z) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 3 / 6 * Real.exp (-z * t))) =
      ENNReal.ofReal (z ^ 4)⁻¹ := by
  have h_integrable' : IntegrableOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-z * t)) (Ioi 0) := by
    simpa only [Real.rpow_ofNat, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3) (by norm_num) zero_lt_one hz
  have h_integrable : IntegrableOn (fun t : ℝ ↦ t ^ 3 / 6 * Real.exp (-z * t)) (Ioi 0) :=
    (h_integrable'.div_const 6).congr
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun t _ ↦ by dsimp; ring)
  have h_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      (fun t : ℝ ↦ t ^ 3 / 6 * Real.exp (-z * t)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht0 := mem_Ioi.mp ht
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal h_integrable h_nn]
  congr 1
  simp_rw [show ∀ t : ℝ, t ^ 3 / 6 * Real.exp (-z * t) = (t ^ 3 * Real.exp (-z * t)) / 6 by
    intro t; ring]
  rw [integral_div]
  have h_int := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := z) (by norm_num) hz
  norm_num only [show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat, neg_mul] at h_int
  simp_rw [neg_mul]
  rw [h_int, show Real.Gamma 4 = 6 by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial], div_pow, one_pow, one_div]
  ring

private theorem gaussianColumnEnergy_measurable (p : ℕ) :
    Measurable (gaussianColumnEnergy : Sample (Fin p) → ℝ) := by
  unfold gaussianColumnEnergy
  simp_rw [norm_coordinate_sq]
  fun_prop

private theorem gaussianColumnEnergy_laplace {p : ℕ} {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-gaussianColumnEnergy x * t)) ∂law (Fin p)) =
      ENNReal.ofReal ((1 + t) ^ (-(p : ℝ))) := by
  have ht' : -t < 1 := by linarith
  have h_exponent (x : Sample (Fin p)) :
      -gaussianColumnEnergy x * t = ∑ i : Fin p, -t * ‖coordinate i x‖ ^ 2 := by
    rw [gaussianColumnEnergy, ← Finset.mul_sum]
    ring
  simp_rw [h_exponent]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_sum_mul_norm_coordinate_sq (fun _ ↦ -t) (fun _ ↦ ht'))
    (ae_of_all _ (fun _ ↦ (Real.exp_pos _).le)),
    integral_exp_sum_mul_norm_coordinate_sq (fun _ ↦ -t) (fun _ ↦ ht')]
  congr 1
  rw [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
    Real.rpow_neg (by linarith), Real.rpow_natCast]

private theorem gaussianColumnEnergy_inverse_fourth_lintegral {p : ℕ} (hp : 4 < p) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnEnergy x ^ 4)⁻¹ ∂law (Fin p)) =
      ENNReal.ofReal (((p : ℝ) - 1) * (p - 2) * (p - 3) * (p - 4))⁻¹ := by
  calc
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (t ^ 3 / 6 * Real.exp (-gaussianColumnEnergy x * t))) ∂law (Fin p) := by
      apply lintegral_congr_ae
      filter_upwards [gaussianColumnEnergy_ae_pos (by omega : 0 < p)] with x hx
      exact (fourth_inv_laplace hx).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal
        (t ^ 3 / 6 * Real.exp (-gaussianColumnEnergy x * t)) ∂law (Fin p) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      have he : Measurable (fun w : Sample (Fin p) × ℝ ↦ gaussianColumnEnergy w.1) :=
        (gaussianColumnEnergy_measurable p).comp measurable_fst
      exact ((measurable_snd.pow_const 3).div_const 6 |>.mul (he.neg.mul measurable_snd).exp).ennreal_ofReal
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 3 / 6 * (1 + t) ^ (-(p : ℝ))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht0 := mem_Ioi.mp ht
      simp_rw [ENNReal.ofReal_mul (show 0 ≤ t ^ 3 / 6 by positivity)]
      have hm : Measurable (fun x : Sample (Fin p) ↦ ENNReal.ofReal (Real.exp (-gaussianColumnEnergy x * t))) :=
        ((gaussianColumnEnergy_measurable p).neg.mul_const t).exp.ennreal_ofReal
      rw [lintegral_const_mul _ hm, gaussianColumnEnergy_laplace ht0]
    _ = _ := halfline_fourth_transform (by exact_mod_cast hp)

/-- Inverse fourth moment of the normalized column of independent circular
complex Gaussians. The constant is the paper's `A_p`. -/
theorem gaussianColumn_inverse_fourth {p : ℕ} (hp : 4 < p) :
    Integrable (fun x : Sample (Fin p) ↦ (gaussianColumnMean x ^ 4)⁻¹) (law (Fin p)) ∧
      (∫ x, (gaussianColumnMean x ^ 4)⁻¹ ∂law (Fin p)) =
        (p : ℝ) ^ 4 / ((p - 1) * (p - 2) * (p - 3) * (p - 4)) := by
  have h_meas : AEStronglyMeasurable (fun x ↦ (gaussianColumnEnergy x ^ 4)⁻¹) (law (Fin p)) :=
    ((gaussianColumnEnergy_measurable p).pow_const 4).inv.aestronglyMeasurable
  have h_nn : 0 ≤ᵐ[law (Fin p)] (fun x ↦ (gaussianColumnEnergy x ^ 4)⁻¹) :=
    (gaussianColumnEnergy_ae_pos (by omega : 0 < p)).mono fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx.le _)
  have h_int : Integrable (fun x ↦ (gaussianColumnEnergy x ^ 4)⁻¹) (law (Fin p)) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable h_meas h_nn,
      gaussianColumnEnergy_inverse_fourth_lintegral hp]
    exact ENNReal.ofReal_ne_top
  have hp' : (4 : ℝ) < p := by exact_mod_cast hp
  have h_nonneg : 0 ≤ (((p : ℝ) - 1) * (p - 2) * (p - 3) * (p - 4))⁻¹ := by
    have hp₁ : 0 < (p : ℝ) - 1 := by linarith
    have hp₂ : 0 < (p : ℝ) - 2 := by linarith
    have hp₃ : 0 < (p : ℝ) - 3 := by linarith
    have hp₄ : 0 < (p : ℝ) - 4 := by linarith
    positivity
  have h := gaussianColumnEnergy_inverse_fourth_lintegral hp
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn] at h
  have h_mean := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nn), ENNReal.toReal_ofReal h_nonneg] at h_mean
  simp_rw [gaussianColumnMean, div_pow, inv_div, div_eq_mul_inv ((p : ℝ) ^ 4)]
  exact ⟨h_int.const_mul _, by rw [integral_const_mul, h_mean]⟩

/-- An arbitrary convex mixture of Gaussian column norms has the same inverse
moment bound. The column samples may be dependent. -/
theorem gaussianColumn_mixture_inverse_fourth {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (w : J → ℝ) {p : ℕ} (hp : 4 < p) (Y : J → Ω → Sample (Fin p))
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hlaw : ∀ j, MeasurePreserving (Y j) μ (law (Fin p))) :
    Integrable (fun ω ↦ ((∑ j, w j * gaussianColumnMean (Y j ω)) ^ 4)⁻¹) μ ∧
      (∫ ω, ((∑ j, w j * gaussianColumnMean (Y j ω)) ^ 4)⁻¹ ∂μ) ≤
        (p : ℝ) ^ 4 / ((p - 1) * (p - 2) * (p - 3) * (p - 4)) := by
  let C := (p : ℝ) ^ 4 / ((p - 1) * (p - 2) * (p - 3) * (p - 4))
  let f (x : Sample (Fin p)) := (gaussianColumnMean x ^ 4)⁻¹
  have h_int : Integrable f (law (Fin p)) := (gaussianColumn_inverse_fourth hp).1
  have hm : Measurable (gaussianColumnMean : Sample (Fin p) → ℝ) :=
    (gaussianColumnEnergy_measurable p).div_const _
  have h_mean (j : J) : Measurable (fun ω ↦ gaussianColumnMean (Y j ω)) := hm.comp (hlaw j).measurable
  have hPos' : ∀ᵐ x ∂law (Fin p), 0 < gaussianColumnMean x := by
    filter_upwards [gaussianColumnEnergy_ae_pos (by omega : 0 < p)] with x hx
    exact div_pos hx (by exact_mod_cast (show 0 < p by omega))
  have hPos : ∀ᵐ ω ∂μ, ∀ j, 0 < gaussianColumnMean (Y j ω) := by
    rw [ae_all_iff]
    intro j
    exact (hlaw j).quasiMeasurePreserving.ae hPos'
  have hInt (j : J) : Integrable (fun ω ↦ f (Y j ω)) μ :=
    ((hlaw j).integrable_comp h_int.aestronglyMeasurable).mpr h_int
  have hMoment (j : J) : (∫ ω, f (Y j ω) ∂μ) = C := by
    have hfm : Measurable f := (hm.pow_const 4).inv
    rw [← integral_map (hlaw j).aemeasurable hfm.aestronglyMeasurable, (hlaw j).map_eq]
    exact (gaussianColumn_inverse_fourth hp).2
  have hJensen : ∀ᵐ ω ∂μ,
      ((∑ j, w j * gaussianColumnMean (Y j ω)) ^ 4)⁻¹ ≤ ∑ j, w j * f (Y j ω) := by
    filter_upwards [hPos] with ω hω
    simpa only [f, show (-4 : ℤ) = -(↑(4 : ℕ)) by norm_num, zpow_neg, zpow_natCast] using
      Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ w (fun j ↦ gaussianColumnMean (Y j ω))
        (fun j _ ↦ hw j) hsum (fun j _ ↦ hω j) (-4)
  have hRhs : Integrable (fun ω ↦ ∑ j, w j * f (Y j ω)) μ :=
    integrable_finsetSum _ fun j _ ↦ (hInt j).const_mul _
  have hLhs : Integrable (fun ω ↦ ((∑ j, w j * gaussianColumnMean (Y j ω)) ^ 4)⁻¹) μ := by
    have hm' : Measurable (fun ω ↦ ∑ j, w j * gaussianColumnMean (Y j ω)) := by
      have h_meas (j : J) : Measurable (fun ω ↦ w j * gaussianColumnMean (Y j ω)) :=
        (h_mean j).const_mul _
      fun_prop
    refine hRhs.mono' (hm'.pow_const 4 |>.inv.aestronglyMeasurable) ?_
    filter_upwards [hJensen] with ω hω
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hLhs, ?_⟩
  calc
    _ ≤ ∫ ω, ∑ j, w j * f (Y j ω) ∂μ := integral_mono_ae hLhs hRhs hJensen
    _ = (∑ j, w j) * C := by
      rw [integral_finsetSum _ (fun j _ ↦ (hInt j).const_mul _), Finset.sum_mul]
      simp only [integral_const_mul, hMoment]
    _ = C := by rw [hsum, one_mul]

end PEPSProofs.ReadoutBorn
