import PEPSProofs.ReadoutGamma

/-! Exact lower-order inverse moments of independent Gaussian columns,
using the scalar Gaussian Laplace transform and Mathlib's Gamma integral. -/

open MeasureTheory QICLean.ComplexGaussian Set
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem columnEnergy_measurable (p : ℕ) :
    Measurable (gaussianColumnEnergy : Sample (Fin p) → ℝ) := by
  unfold gaussianColumnEnergy
  simp_rw [norm_coordinate_sq]
  fun_prop

private theorem columnEnergy_lintegral_exp {p : ℕ} {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-gaussianColumnEnergy x * t)) ∂law (Fin p)) =
      ENNReal.ofReal ((1 + t) ^ (-(p : ℝ))) := by
  have ht' : -t < 1 := by linarith
  have hExp (x : Sample (Fin p)) :
      -gaussianColumnEnergy x * t = ∑ i : Fin p, -t * ‖coordinate i x‖ ^ 2 := by
    rw [gaussianColumnEnergy, ← Finset.mul_sum]
    ring
  simp_rw [hExp]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_sum_mul_norm_coordinate_sq (fun _ ↦ -t) (fun _ ↦ ht'))
    (ae_of_all _ (fun _ ↦ (Real.exp_pos _).le)),
    integral_exp_sum_mul_norm_coordinate_sq (fun _ ↦ -t) (fun _ ↦ ht')]
  congr 1
  rw [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
    Real.rpow_neg (by linarith), Real.rpow_natCast]

private theorem inverseRpow_laplace {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) / Real.Gamma s * Real.exp (-z * t))) =
      ENNReal.ofReal (z ^ (-s)) := by
  let f (t : ℝ) := t ^ (s - 1) * Real.exp (-z * t)
  have hg : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := by
    simpa only [f, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (by linarith) zero_lt_one hz
  have hEq (t : ℝ) : t ^ (s - 1) / Real.Gamma s * Real.exp (-z * t) = f t / Real.Gamma s := by
    unfold f
    ring
  simp_rw [hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.div_const _)
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun t ht ↦
      div_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le) hg.le)]
  rw [integral_div]
  congr 1
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hz
  simp only [f, neg_mul] at hi ⊢
  rw [hi, Real.rpow_neg hz.le]
  field_simp [hg.ne', (Real.rpow_pos_of_pos hz s).ne']
  rw [one_div, Real.inv_rpow hz.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hz s).ne']

/-- Mellin integral for an unnormalized Gaussian column. -/
theorem gaussianColumnEnergy_inverse_rpow_lintegral {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnEnergy x ^ (-s)) ∂law (Fin p)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) / Real.Gamma s * (1 + t) ^ (-(p : ℝ))) := by
  calc
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (t ^ (s - 1) / Real.Gamma s * Real.exp (-gaussianColumnEnergy x * t))) ∂law (Fin p) := by
      apply lintegral_congr_ae
      filter_upwards [gaussianColumnEnergy_ae_pos hp] with x hx
      exact (inverseRpow_laplace hs hx).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal
        (t ^ (s - 1) / Real.Gamma s * Real.exp (-gaussianColumnEnergy x * t)) ∂law (Fin p) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      have he : Measurable (fun w : Sample (Fin p) × ℝ ↦ gaussianColumnEnergy w.1) :=
        (columnEnergy_measurable p).comp measurable_fst
      exact ((measurable_snd.pow_const (s - 1)).div_const _ |>.mul (he.neg.mul measurable_snd).exp).ennreal_ofReal
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht0 := mem_Ioi.mp ht
      have hGamma := Real.Gamma_pos_of_pos hs
      simp_rw [ENNReal.ofReal_mul (show 0 ≤ t ^ (s - 1) / Real.Gamma s by positivity)]
      have hm : Measurable (fun x : Sample (Fin p) ↦ ENNReal.ofReal (Real.exp (-gaussianColumnEnergy x * t))) :=
        ((columnEnergy_measurable p).neg.mul_const t).exp.ennreal_ofReal
      rw [lintegral_const_mul _ hm, columnEnergy_lintegral_exp ht0]

private theorem shiftedColumnPowerIntegral {s : ℝ} (hs : s < -1) :
    (∫ t in Ioi (0 : ℝ), (1 + t) ^ s) = (-(s + 1))⁻¹ := by
  let e := MeasurableEquiv.addLeft (1 : ℝ)
  have hmap : Measure.map e volume = volume := map_add_left_eq_self _ _
  have hpre : e ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by
    ext t
    change (1 < 1 + t) ↔ 0 < t
    constructor <;> intro h <;> linarith
  have h := setIntegral_map_equiv (μ := volume) e (fun t : ℝ ↦ t ^ s) (Ioi 1)
  rw [hmap, hpre] at h
  calc
    _ = ∫ t in Ioi (1 : ℝ), t ^ s := h.symm
    _ = _ := by rw [integral_Ioi_rpow_of_lt hs zero_lt_one, Real.one_rpow, inv_neg, neg_div, one_div]

private theorem halfline_second {p : ℝ} (hp : 2 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * (1 + t) ^ (-p))) =
      ENNReal.ofReal ((p - 1) * (p - 2))⁻¹ := by
  let g (k t : ℝ) := (1 + t) ^ (k - p)
  have hg (k : ℝ) (hk : k ≤ 1) : IntegrableOn (g k) (Ioi (0 : ℝ)) := by
    simpa only [g, add_comm (1 : ℝ)] using
      integrableOn_add_rpow_Ioi_of_lt (show k - p < -1 by linarith) (show -(1 : ℝ) < 0 by norm_num)
  have heq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : t * (1 + t) ^ (-p) = g 1 t - g 0 t := by
    have hpos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
    simp only [g, sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, Real.rpow_zero]
    ring
  have heq' := (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono heq
  have hi := ((hg 1 le_rfl).sub (hg 0 (by norm_num))).congr (Filter.EventuallyEq.symm heq')
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ t * (1 + t) ^ (-p) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (mem_Ioi.mp ht).le (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_congr_ae heq']
  congr 1
  rw [integral_sub (hg 1 le_rfl) (hg 0 (by norm_num))]
  simp only [g]
  rw [shiftedColumnPowerIntegral (by linarith : 1 - p < -1),
    shiftedColumnPowerIntegral (by linarith : 0 - p < -1)]
  simp_rw [show -(1 - p + 1) = p - 2 by ring, show -(0 - p + 1) = p - 1 by ring]
  field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]
  ring

private theorem halfline_third {p : ℝ} (hp : 3 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2 / 2 * (1 + t) ^ (-p))) =
      ENNReal.ofReal ((p - 1) * (p - 2) * (p - 3))⁻¹ := by
  let g (k t : ℝ) := (1 + t) ^ (k - p)
  have hg (k : ℝ) (hk : k ≤ 2) : IntegrableOn (g k) (Ioi (0 : ℝ)) := by
    simpa only [g, add_comm (1 : ℝ)] using
      integrableOn_add_rpow_Ioi_of_lt (show k - p < -1 by linarith) (show -(1 : ℝ) < 0 by norm_num)
  have heq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      t ^ 2 / 2 * (1 + t) ^ (-p) = (g 2 t - 2 * g 1 t + g 0 t) / 2 := by
    have hpos : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
    simp only [g, sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, Real.rpow_zero, Real.rpow_ofNat]
    ring
  have heq' := (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono heq
  have h2 := hg 2 le_rfl
  have h1 := (hg 1 (by norm_num)).const_mul 2
  have h0 := hg 0 (by norm_num)
  have hi := (((h2.sub h1).add h0).div_const 2).congr (Filter.EventuallyEq.symm heq')
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ t ^ 2 / 2 * (1 + t) ^ (-p) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_congr_ae heq']
  congr 1
  have h21 : IntegrableOn (fun t ↦ g 2 t - 2 * g 1 t) (Ioi (0 : ℝ)) := h2.sub h1
  rw [integral_div, integral_add h21 h0, integral_sub h2 h1, integral_const_mul]
  simp only [g]
  rw [shiftedColumnPowerIntegral (by linarith : 2 - p < -1),
    shiftedColumnPowerIntegral (by linarith : 1 - p < -1),
    shiftedColumnPowerIntegral (by linarith : 0 - p < -1)]
  simp_rw [show -(2 - p + 1) = p - 3 by ring, show -(1 - p + 1) = p - 2 by ring,
    show -(0 - p + 1) = p - 1 by ring]
  field_simp [show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith, show p - 3 ≠ 0 by linarith]
  ring

def readoutGammaSecond (p : ℝ) : ℝ := p ^ 2 / ((p - 1) * (p - 2))

def readoutGammaThird (p : ℝ) : ℝ := p ^ 3 / ((p - 1) * (p - 2) * (p - 3))

private theorem normalizedColumnMoment {p m : ℕ} {a : ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (gaussianColumnEnergy x ^ (-(m : ℝ))) ∂law (Fin p)) = ENNReal.ofReal a) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-(m : ℝ))) ∂law (Fin p)) =
      ENNReal.ofReal ((p : ℝ) ^ m * a) := by
  have hn (x : Sample (Fin p)) : 0 ≤ gaussianColumnEnergy x := by unfold gaussianColumnEnergy; positivity
  have hScale (x : Sample (Fin p)) : gaussianColumnMean x ^ (-(m : ℝ)) =
      (p : ℝ) ^ m * gaussianColumnEnergy x ^ (-(m : ℝ)) := by
    rw [gaussianColumnMean, Real.rpow_neg (div_nonneg (hn x) (Nat.cast_nonneg _)),
      Real.rpow_natCast, div_pow, inv_div, Real.rpow_neg (hn x), Real.rpow_natCast, div_eq_mul_inv]
  have hm : Measurable (fun x : Sample (Fin p) ↦ ENNReal.ofReal (gaussianColumnEnergy x ^ (-(m : ℝ)))) :=
    ((columnEnergy_measurable p).pow_const _).ennreal_ofReal
  simp_rw [hScale, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg p) m)]
  rw [lintegral_const_mul _ hm, h]

/-- Leaf inverse moment of a normalized complex Gaussian column. -/
theorem gaussianColumn_inverse_second_lintegral {p : ℕ} (hp : 2 < p) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-2 : ℝ)) ∂law (Fin p)) =
      ENNReal.ofReal (readoutGammaSecond p) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have hGamma : Real.Gamma 2 = 1 := by simp
  have hMoment := gaussianColumnEnergy_inverse_rpow_lintegral (by omega : 0 < p) (show (0 : ℝ) < 2 by norm_num)
  rw [hGamma, show (2 : ℝ) - 1 = 1 by norm_num] at hMoment
  simp only [Real.rpow_one, div_one] at hMoment
  rw [halfline_second hp'] at hMoment
  simpa only [readoutGammaSecond, div_eq_mul_inv, Nat.cast_ofNat] using normalizedColumnMoment (m := 2) hMoment

/-- Third normalized Gaussian column moment for the core interpolation. -/
theorem gaussianColumn_inverse_third_lintegral {p : ℕ} (hp : 3 < p) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnMean x ^ (-3 : ℝ)) ∂law (Fin p)) =
      ENNReal.ofReal (readoutGammaThird p) := by
  have hp' : (3 : ℝ) < p := by exact_mod_cast hp
  have hGamma : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  have hMoment := gaussianColumnEnergy_inverse_rpow_lintegral (by omega : 0 < p) (show (0 : ℝ) < 3 by norm_num)
  rw [hGamma, show (3 : ℝ) - 1 = 2 by norm_num] at hMoment
  simp only [Real.rpow_ofNat] at hMoment
  rw [halfline_third hp'] at hMoment
  simpa only [readoutGammaThird, div_eq_mul_inv, Nat.cast_ofNat] using normalizedColumnMoment (m := 3) hMoment

end PEPSProofs.ReadoutBorn
