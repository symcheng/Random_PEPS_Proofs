import PEPSProofs.CheckerboardCurveModes
import PEPSProofs.CheckerboardCurveSpectrum

/-! Comparison at a common positive Laplace tilt in fd:eq:checker6spectral.
The proof of the normalized purity inequality does not divide by a
possibly zero eigenvalue. -/

open MeasureTheory Finset
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {v : I → ℝ} {a k P : ℝ}

def cbCurveWeight (v : I → ℝ) (a : ℝ) (i : I) := v i / (1 + a * v i)

theorem cbCurve_weighted_sq (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (ha : 0 ≤ a) :
    let w := cbCurveWeight v a
    (∑ i, w i ^ 2) ≤ (∑ i, w i) * (∑ i, v i * w i) := by
  intro w
  have hi (i : I) : w i + a * (v i * w i) = v i := by
    have hd : 0 < 1 + a * v i := by have := hv i; positivity
    unfold w cbCurveWeight
    linear_combination div_mul_cancel₀ (v i) hd.ne'
  have H := sum_congr (s₁ := univ) rfl fun i _ ↦ hi i
  have H' := sum_congr (s₁ := univ) rfl fun i _ ↦
    (show w i ^ 2 + a * (v i * (w i ^ 2)) = v i * w i by linear_combination w i * hi i)
  simp only [sum_add_distrib, ← mul_sum, ht] at H H'
  let c := ∑ i, v i * w i
  have hc : c ^ 2 ≤ ∑ i, v i * w i ^ 2 := by
    have h := sum_nonneg (s := univ) fun i _ ↦ mul_nonneg (hv i) (sq_nonneg (w i - c))
    simp_rw [sub_sq, mul_add, mul_sub, show ∀ i, v i * (2 * w i * c) = v i * w i * (2 * c)
      from fun i ↦ by ring, sum_add_distrib, sum_sub_distrib, ← sum_mul, ht] at h
    unfold c at *
    linarith
  unfold c at hc
  linear_combination a * hc + H' - (∑ i, v i * w i) * H

theorem cbCurve_tilt_purity (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1) (ha : 0 ≤ a) :
    let w := cbCurveWeight v a
    (∑ i, w i ^ 2) ≤ (∑ i, v i ^ 2) * (∑ i, w i) ^ 2 := by
  intro w
  have h : (∑ i, w i ^ 2) ^ 2 ≤ ((∑ i, v i ^ 2) * (∑ i, w i) ^ 2) * (∑ i, w i ^ 2) := by
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (cbCurve_weighted_sq hv ht ha) 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ v w)
      (sq_nonneg _)).trans_eq (by ring)
  rcases (show 0 ≤ ∑ i, w i ^ 2 from sum_nonneg fun _ _ ↦ sq_nonneg _).eq_or_lt with he | hp
  · rw [← he]
    positivity
  rw [sq] at h
  exact le_of_mul_le_mul_right h hp

def cbCurveRatio (k P : ℝ) := (k + 1) * P / (k + P)

theorem cbCurve_radial_compare (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (hp : ∑ i, v i ^ 2 = P) (ha : 0 ≤ a) (hk : 0 < k) :
    let w := cbCurveWeight v a
    (1 + 1 / k) * (∑ i, w i ^ 2) ≤
      cbCurveRatio k P * ((∑ i, w i) ^ 2 + (∑ i, w i ^ 2) / k) := by
  intro w
  have hp0 := (cbWard_purity_pos v ht hp).2
  have h := cbCurve_tilt_purity hv ht ha
  dsimp only at h
  rw [hp] at h
  unfold cbCurveRatio w
  field_simp
  linear_combination k * h

theorem cbCurve_inverse_first (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (hp : ∑ i, v i ^ 2 = P) (hp1 : P < 1) :
    CbCurveIntegral (checkerboardGaussianRayNormalizer v) (1 - P)⁻¹ := by
  have h0 := (cbWard_purity_pos v ht hp).2
  have hk : (0 : ℕ) + (1 : ℝ) < P⁻¹ := by
    rw [Nat.cast_zero, zero_add, ← one_div, lt_div_iff₀ h0]
    simpa using hp1
  have hq : 0 < 12 * P := by positivity
  obtain ⟨hi, he⟩ := cbCurve_scaled 0 (by rw [mul_div_cancel_left₀ _ (by norm_num)] :
    P⁻¹ = (12 * P / 12)⁻¹) hq hk
  norm_num [cbCurveInverse, show (1 : ℝ) / 12 * (12 * P) = P by ring] at hi he
  have hl : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
      0 ≤ checkerboardGaussianRayNormalizer v t ∧
      checkerboardGaussianRayNormalizer v t ≤ (1 + t / P⁻¹) ^ (-P⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    have hx := (Set.mem_Ioi.mp ht').le
    exact ⟨cbCurve_normalizer_nonneg hv hx, cbWard_normalizer v hv ht hp h0 hx⟩
  simp only [div_inv_eq_mul] at hl
  have hi₀ : IntegrableOn (checkerboardGaussianRayNormalizer v) (Set.Ioi 0) := by
    apply hi.mono' (by unfold checkerboardGaussianRayNormalizer; fun_prop)
    exact hl.mono fun _ h ↦ (Real.norm_of_nonneg h.1).trans_le h.2
  exact ⟨hi₀, (integral_mono_ae hi₀ hi (hl.mono fun _ h ↦ h.2)).trans_eq he⟩

theorem cbCurve_ray_deriv (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (checkerboardGaussianRayNormalizer v)
      (-(checkerboardGaussianRayNormalizer v t * ∑ i, cbCurveWeight v t i)) t := by
  classical
  let f (i : I) (x : ℝ) := (1 + x * v i)⁻¹
  have hd (i : I) (_ : i ∈ univ) : HasDerivAt (f i) (-(f i t * cbCurveWeight v t i)) t := by
    have h := (hv i)
    convert (((hasDerivAt_id' t).mul_const (v i)).const_add 1).inv (by positivity) using 1
    simp only [f, cbCurveWeight, div_eq_mul_inv, ← inv_pow]
    ring
  convert HasDerivAt.fun_finsetProd hd using 1
  · rfl
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  change -((∏ j, f j t) * _) = _
  rw [← prod_erase_mul _ _ hi, smul_eq_mul]
  ring

def cbCurveMean (v : I → ℝ) (t : ℝ) := ∑ i, cbCurveWeight v t i

theorem cbCurve_mean_deriv (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (cbCurveMean v) (-(∑ i, cbCurveWeight v t i ^ 2)) t := by
  have hd (i : I) (_ : i ∈ univ) :
      HasDerivAt (fun x ↦ cbCurveWeight v x i) (-(cbCurveWeight v t i ^ 2)) t := by
    have h := hv i
    convert (hasDerivAt_const t (v i)).div
      (((hasDerivAt_id' t).mul_const (v i)).const_add 1) (by positivity) using 1
    · rfl
    simp only [cbCurveWeight, div_pow]
    ring
  rw [← sum_neg_distrib]
  exact HasDerivAt.fun_sum hd

def cbCurveEndpoint (v : I → ℝ) (t : ℝ) :=
  t * checkerboardGaussianRayNormalizer v t +
    t ^ 2 / 2 * checkerboardGaussianRayNormalizer v t * cbCurveMean v t

def cbCurveSecond (v : I → ℝ) (t : ℝ) :=
  t ^ 2 / 2 * checkerboardGaussianRayNormalizer v t *
    (cbCurveMean v t ^ 2 + ∑ i, cbCurveWeight v t i ^ 2)

theorem cbCurve_endpoint_deriv (hv : ∀ i, 0 ≤ v i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (cbCurveEndpoint v)
      (checkerboardGaussianRayNormalizer v t - cbCurveSecond v t) t := by
  have h := hasDerivAt_id' t
  have hz := cbCurve_ray_deriv hv ht
  have hw := cbCurve_mean_deriv hv ht
  convert (h.mul hz).add (((((h.pow 2).div_const 2).mul hz)).mul hw) using 1
  · rfl
  simp only [Pi.mul_apply, Pi.pow_apply, cbCurveSecond, cbCurveMean]
  ring

open Filter

/-- Keep the nonnegative boundary term at every finite upper limit.
Only integrability of the original normalizer is required. -/
theorem cbCurve_integral_boundary {f g F : ℝ → ℝ}
    (hi : IntegrableOn g (Set.Ioi 0)) (hf : ContinuousOn f (Set.Ici 0))
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t) (hg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hF : ∀ t, 0 ≤ t → F 0 ≤ F t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt F (g t - f t) t) :
    CbCurveIntegral f (∫ t in Set.Ioi 0, g t) := by
  have hf' (b : ℝ) : IntegrableOn f (Set.Ioc 0 b) :=
    (hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hb (b : ℝ) (h : 0 ≤ b) :
      (∫ t in (0 : ℝ)..b, f t) ≤ ∫ t in Set.Ioi 0, g t := by
    have hf₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (hf' b)
    have hg₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
      (hi.mono_set Set.Ioc_subset_Ioi_self)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
      (fun t ht ↦ hd t (by rw [Set.uIcc_of_le h] at ht; exact ht.1)) (hg₁.sub hf₁)
    rw [intervalIntegral.integral_sub hg₁ hf₁] at he
    refine (sub_nonneg.mp (he.symm ▸ sub_nonneg.mpr (hF b h) :
      0 ≤ (∫ t in (0 : ℝ)..b, g t) - ∫ t in (0 : ℝ)..b, f t)).trans ?_
    rw [intervalIntegral.integral_of_le h]
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hg t (Set.mem_Ioi.mp ht).le
    · exact Filter.Eventually.of_forall fun _ ht ↦ ht.1
  have ht : IntegrableOn f (Set.Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (∫ t in Set.Ioi 0, g t)
      0 hf' tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b h
    refine le_trans (le_of_eq ?_) (hb b h)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact Real.norm_of_nonneg (hn t ht.1)
  refine ⟨ht, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 ht tendsto_id) ?_⟩
  exact (eventually_ge_atTop 0).mono fun b h ↦ hb b h

theorem cbCurve_second_bound (hv : ∀ i, 0 ≤ v i)
    (hi : IntegrableOn (checkerboardGaussianRayNormalizer v) (Set.Ioi 0)) :
    CbCurveIntegral (cbCurveSecond v) (∫ t in Set.Ioi 0, checkerboardGaussianRayNormalizer v t) := by
  have hw (t : ℝ) (ht : 0 ≤ t) (i : I) : 0 ≤ cbCurveWeight v t i := by
    have := hv i
    unfold cbCurveWeight
    positivity
  refine cbCurve_integral_boundary (F := cbCurveEndpoint v) hi ?_ ?_
    (fun _ ht ↦ cbCurve_normalizer_nonneg hv ht) ?_ (fun _ ht ↦ cbCurve_endpoint_deriv hv ht)
  · have hz : ContinuousOn (checkerboardGaussianRayNormalizer v) (Set.Ici 0) :=
      fun t ht ↦ (cbCurve_ray_deriv hv ht).continuousAt.continuousWithinAt
    have hm : ContinuousOn (cbCurveMean v) (Set.Ici 0) :=
      fun t ht ↦ (cbCurve_mean_deriv hv ht).continuousAt.continuousWithinAt
    have hc (i : I) : ContinuousOn (fun t ↦ cbCurveWeight v t i) (Set.Ici 0) :=
      continuousOn_const.div (by fun_prop) fun t ht ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hv i))).ne'
    unfold cbCurveSecond
    fun_prop
  · intro t ht
    have := cbCurve_normalizer_nonneg hv ht
    unfold cbCurveSecond
    positivity
  · intro t ht
    have := cbCurve_normalizer_nonneg hv ht
    have hm : 0 ≤ cbCurveMean v t := sum_nonneg fun i _ ↦ hw t ht i
    simp only [cbCurveEndpoint, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    positivity

end PEPSProofs.ReadoutBorn
