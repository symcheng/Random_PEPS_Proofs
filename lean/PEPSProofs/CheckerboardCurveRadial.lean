import PEPSProofs.CheckerboardCurveRadii

/-! The common Laplace integral in the trace-one spectral bound.
The input eigenvalues are repeated once per output row. The conclusion
is an inequality for the explicit integral, without any assumptions
about the Hessian of a Gaussian expectation. -/

open MeasureTheory Finset
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {v : I → ℝ} {k : ℕ} {P : ℝ}

def cbCurveRepeat (k : ℕ) (v : I → ℝ) (j : Fin k × I) := v j.2 / k

theorem cbCurve_repeat (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (hp : ∑ i, v i ^ 2 = P) :
    (∀ j, 0 ≤ cbCurveRepeat k v j) ∧ ∑ j, cbCurveRepeat k v j = 1 ∧
      ∑ j, cbCurveRepeat k v j ^ 2 = P / k := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨fun j ↦ div_nonneg (hv _) hk₀.le, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [cbCurveRepeat, ← sum_div, ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [Fintype.sum_prod_type]
    simp only [cbCurveRepeat, div_pow, ← sum_div, hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem cbCurve_repeat_weight (hk : 3 ≤ k) (v : I → ℝ) (t : ℝ) :
    cbCurveMean (cbCurveRepeat k v) t = cbCurveMean v (t / k) ∧
    (∑ j, cbCurveWeight (cbCurveRepeat k v) t j ^ 2) =
      (∑ i, cbCurveWeight v (t / k) i ^ 2) / k := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have he (j : Fin k × I) :
      cbCurveWeight (cbCurveRepeat k v) t j = cbCurveWeight v (t / k) j.2 / k := by
    unfold cbCurveWeight cbCurveRepeat
    rw [show t * (v j.2 / k) = t / k * v j.2 by ring, div_right_comm]
  unfold cbCurveMean
  constructor <;> rw [Fintype.sum_prod_type] <;>
    simp only [he, div_pow, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] <;>
    field_simp

def cbCurveRadialDensity (k : ℕ) (v : I → ℝ) (t : ℝ) :=
  t ^ 2 / 2 * checkerboardGaussianRayNormalizer (cbCurveRepeat k v) t *
    ((1 + 1 / (k : ℝ)) * ∑ i, cbCurveWeight v (t / k) i ^ 2)

theorem cbCurve_radial_density (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (hp : ∑ i, v i ^ 2 = P) {t : ℝ} (ht' : 0 ≤ t) :
    0 ≤ cbCurveRadialDensity k v t ∧ cbCurveRadialDensity k v t ≤
      cbCurveRatio k P * cbCurveSecond (cbCurveRepeat k v) t := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hz := cbCurve_normalizer_nonneg (cbCurve_repeat hk hv ht hp).1 ht'
  obtain ⟨h₁, h₂⟩ := cbCurve_repeat_weight hk v t
  unfold cbCurveRadialDensity cbCurveSecond
  refine ⟨by positivity, ?_⟩
  rw [h₁, h₂, mul_left_comm (cbCurveRatio k P)]
  exact mul_le_mul_of_nonneg_left (cbCurve_radial_compare hv ht hp (by positivity) hk₀)
    (by positivity)

theorem cbCurve_radial_mean (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (hp : ∑ i, v i ^ 2 = P) :
    let Z := checkerboardGaussianRayNormalizer (cbCurveRepeat k v)
    CbCurveIntegral Z (1 - P / k)⁻¹ ∧
      CbCurveIntegral (cbCurveRadialDensity k v) (cbCurveRatio k P * ∫ t in Set.Ioi 0, Z t) := by
  intro Z
  have hk₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hp' := (cbCurve_probability hv ht).2
  rw [hp] at hp'
  have hr : 0 ≤ cbCurveRatio k P := by have := hp'.1; unfold cbCurveRatio; positivity
  obtain ⟨he, hs, hc⟩ := cbCurve_repeat hk hv ht hp
  have hZ := cbCurve_inverse_first he hs hc ((div_lt_one hk₀).mpr (by linarith [hp'.2]))
  have h₂ := (cbCurve_second_bound he hZ.integrable).scale hr
  have hl : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
      0 ≤ cbCurveRadialDensity k v t ∧ cbCurveRadialDensity k v t ≤
        cbCurveRatio k P * cbCurveSecond (cbCurveRepeat k v) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact cbCurve_radial_density hk hv ht hp (Set.mem_Ioi.mp ht').le
  refine ⟨hZ, ⟨?_, le_trans (integral_mono_of_nonneg (hl.mono fun _ h ↦ h.1)
    h₂.integrable (hl.mono fun _ h ↦ h.2)) h₂.bound⟩⟩
  apply h₂.integrable.mono' (by
    unfold cbCurveRadialDensity checkerboardGaussianRayNormalizer cbCurveWeight
    fun_prop)
  exact hl.mono fun _ h ↦ (Real.norm_of_nonneg h.1).trans_le h.2

def cbCurveRk (k P : ℝ) := (1 - 1 / k ^ 2) * (1 + 2 * P / k) / (1 - P ^ 2 / k ^ 2)

theorem cbCurve_radial_price {r : ℝ} (hr : 3 ≤ r) (hp : P ∈ Set.Icc (0 : ℝ) 1) :
    cbCurveSpectralFactor r (cbCurveRatio r P) * (1 - P / r)⁻¹ = cbCurveRk r P := by
  have h0 : 0 < r := by linarith
  have h₁ : 0 < r - P := by linarith [hp.2]
  have h₂ : 0 < r + P := by linarith [hp.1]
  have h₃ : 0 < r ^ 2 - P ^ 2 := by nlinarith [mul_pos h₁ h₂]
  unfold cbCurveSpectralFactor cbCurveRatio cbCurveRk
  field_simp
  ring

def cbCurveRadial (k : ℕ) (v : I → ℝ) (t : ℝ) :=
  (1 - 1 / (k : ℝ) ^ 2) * checkerboardGaussianRayNormalizer (cbCurveRepeat k v) t +
    (((k : ℝ) - 1) / k ^ 2) * cbCurveRadialDensity k v t

theorem cbCurve_radial (hk : 3 ≤ k) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (hp : ∑ i, v i ^ 2 = P) :
    CbCurveIntegral (cbCurveRadial k v) (cbCurveRk k P) := by
  have hk₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hp' := (cbCurve_probability hv ht).2
  rw [hp] at hp'
  have hr : 0 ≤ cbCurveRatio k P := by have := hp'.1; unfold cbCurveRatio; positivity
  have ha : 0 ≤ 1 - 1 / (k : ℝ) ^ 2 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  have hb : 0 ≤ ((k : ℝ) - 1) / k ^ 2 := div_nonneg (by linarith) (by positivity)
  obtain ⟨hZ, hD⟩ := cbCurve_radial_mean hk hv ht hp
  have h := (hZ.scale ha).add (hD.scale hb)
  refine ⟨h.integrable, h.bound.trans ?_⟩
  rw [← cbCurve_radial_price hk₃ hp']
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hZ.bound hr) hb)).trans_eq ?_
  unfold cbCurveSpectralFactor
  ring

theorem cbCurve_R_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    cbCurveR x ≤ cbCurveR y := by
  have h0 : 0 ≤ y := hx.trans h
  have hd : 0 < 1 - y ^ 2 / 6 ^ 2 := by nlinarith
  unfold cbCurveR
  apply div_le_div₀
  · exact mul_nonneg (by norm_num) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  · exact hd
  · gcongr

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

theorem cbCurve_radial_six [DecidableEq I] {σ : Matrix I I ℂ}
    (hσ : σ.PosSemidef) (hs : σ.trace = 1) :
    CbCurveIntegral (cbCurveRadial 6 hσ.isHermitian.eigenvalues) (cbCurveR (‖σ‖ ^ 2)) := by
  have ht : ∑ i, hσ.isHermitian.eigenvalues i = 1 := by
    simpa [hs, Complex.re_sum] using (congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues).symm
  have hp : ∑ i, hσ.isHermitian.eigenvalues i ^ 2 = ‖σ‖ ^ 2 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hσ.isHermitian.eq, ← pow_two,
      hσ.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [cbCurveR, cbCurveRk, Nat.cast_ofNat] using
    cbCurve_radial (by decide : 3 ≤ 6) hσ.eigenvalues_nonneg ht hp

/-- At each reference tilt the trace-one matrix may be different.
No invertibility assumption on the input or tilted state is used. -/
theorem cbCurve_radial_at_tilt [DecidableEq I] {σ U : Matrix I I ℂ} (hU : U.PosSemidef)
    (hu : U.trace = 1) (hσ : σ.PosSemidef) (hs : σ.trace = 1) {t d : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hb : d ≤ 1 + t / 12 * Real.sqrt (P * ‖U‖ ^ 2))
    (hp : ‖σ‖ ^ 2 ≤ (1 + t / 12 * Real.sqrt (P * ‖U‖ ^ 2)) ^ 2 * P) :
    d * (∫ r in Set.Ioi 0, cbCurveRadial 6 hσ.isHermitian.eigenvalues r) *
      (1 + t / 12 * ‖σ‖ ^ 2 / 2) * checkerboardGaussianRayNormalizer (cbCurveSpectrum hU) t ≤
        cbCurveDensity P hU t := by
  let u := min 1 ((1 + t / 12 * Real.sqrt (P * ‖U‖ ^ 2)) ^ 2 * P)
  have hσu : ‖σ‖ ^ 2 ≤ u := le_min (FrontierHaar.frobenius_sq_le_one_of_density _ hσ hs) hp
  have hu₁ : u ≤ 1 := min_le_left _ _
  have hu₀ := (sq_nonneg _).trans hσu
  have hz := cbCurve_normalizer_nonneg (cbCurve_spectrum hU hu).1 ht
  have hr := (cbCurve_quadratic ⟨hu₀, hu₁⟩).1
  have h := (cbCurve_radial_six hσ hs).bound.trans (cbCurve_R_mono (sq_nonneg _) hσu hu₁)
  unfold cbCurveDensity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left h hd |>.trans (mul_le_mul_of_nonneg_right hb hr))
      (by gcongr) (by positivity) (by positivity)) hz

theorem cbCurve_radial_integral [DecidableEq I] {U : Matrix I I ℂ}
    (hU : U.PosSemidef) (hu : U.trace = 1) (hp : 0 ≤ P)
    {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ f t ∧
      ∃ (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (d : ℝ),
        σ.trace = 1 ∧ 0 ≤ d ∧ d ≤ 1 + t / 12 * Real.sqrt (P * ‖U‖ ^ 2) ∧
        ‖σ‖ ^ 2 ≤ (1 + t / 12 * Real.sqrt (P * ‖U‖ ^ 2)) ^ 2 * P ∧
        f t ≤ d * (∫ r in Set.Ioi 0, cbCurveRadial 6 hσ.isHermitian.eigenvalues r) *
          (1 + t / 12 * ‖σ‖ ^ 2 / 2) * checkerboardGaussianRayNormalizer (cbCurveSpectrum hU) t) :
    CbCurveIntegral f (cbCurveCost P hU) := by
  have hi := (cbCurve_density hp hU hu).2.integrable
  have hl : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), 0 ≤ f t ∧ f t ≤ cbCurveDensity P hU t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨hn, σ, hσ, d, h₁, h₂, h₃, h₄, h₅⟩ := h t ht
    exact ⟨hn, h₅.trans (cbCurve_radial_at_tilt hU hu hσ h₁ (Set.mem_Ioi.mp ht).le h₂ h₃ h₄)⟩
  refine ⟨hi.mono' hf.aestronglyMeasurable ?_, integral_mono_of_nonneg
    (hl.mono fun _ ht ↦ ht.1) hi (hl.mono fun _ ht ↦ ht.2)⟩
  exact hl.mono fun _ ht ↦ (Real.norm_of_nonneg ht.1).trans_le ht.2

end PEPSProofs.ReadoutBorn
