import PEPSProofs.CheckerboardCurveGamma

/-! The measured black singleton at k = 6. The polynomial envelope
controls the Laplace integral, including its convergence. -/

open MeasureTheory Finset
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem CbCurveIntegral.add (hf : CbCurveIntegral f a) (hg : CbCurveIntegral g b) :
    CbCurveIntegral (fun t ↦ f t + g t) (a + b) := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.bound hg.bound

theorem CbCurveIntegral.scale (hf : CbCurveIntegral f a) {r : ℝ} (hr : 0 ≤ r) :
    CbCurveIntegral (fun t ↦ r * f t) (r * a) := by
  refine ⟨hf.integrable.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.bound hr

theorem CbCurveIntegral.sum {J : Type*} {F : J → ℝ → ℝ} {A : J → ℝ} (s : Finset J)
    (h : ∀ i ∈ s, CbCurveIntegral (F i) (A i)) :
    CbCurveIntegral (fun t ↦ ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  have hi := fun i hi ↦ (h i hi).integrable
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_le_sum fun i hi ↦ (h i hi).bound

variable {I : Type*} [Fintype I] {e : I → ℝ} {P Q : ℝ}

def cbCurveTiltRow (b m p : ℕ) (P Q t : ℝ) :=
  (t / 12) ^ b * (1 + t / 12 * Real.sqrt (P * Q)) ^ m * P ^ p

theorem cbCurve_tilt_row (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    (hc : ∑ i, e i ^ 2 = Q / 12) (hq : Q ≤ 1) (hp : 0 ≤ P)
    (b m p : ℕ) (hn : b + m ≤ 6) :
    CbCurveIntegral (fun t ↦ cbCurveTiltRow b m p P Q t * checkerboardGaussianRayNormalizer e t)
      (cbCurveRow b m p P Q) := by
  let w (i : ℕ) := (m.choose i : ℝ) * P ^ p * Real.sqrt (P * Q) ^ i
  have h (i) (hi : i ∈ range (m + 1)) :=
    (cbCurve_gamma he hs hc hq (n := b + i) (by have := mem_range.mp hi; omega)).scale
      (show 0 ≤ w i by unfold w; positivity)
  convert CbCurveIntegral.sum _ h using 1
  · funext t
    unfold cbCurveTiltRow
    rw [add_comm (1 : ℝ), add_pow, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [w, one_pow, pow_add, mul_pow]
    ring
  · unfold cbCurveRow
    exact sum_congr rfl fun i _ ↦ by unfold w; ring

def cbCurveTilt (P Q t : ℝ) :=
  35 / 36 * cbCurveTiltRow 0 1 0 P Q t + 35 / 108 * cbCurveTiltRow 0 3 1 P Q t +
    35 / 72 * cbCurveTiltRow 1 3 1 P Q t + 1 / 27 * cbCurveTiltRow 0 5 2 P Q t +
    13 / 72 * cbCurveTiltRow 1 5 2 P Q t

theorem cbCurve_tilt (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    (hc : ∑ i, e i ^ 2 = Q / 12) (hq : Q ≤ 1) (hp : 0 ≤ P) :
    CbCurveIntegral (fun t ↦ cbCurveTilt P Q t * checkerboardGaussianRayNormalizer e t)
      (cbCurveSeries P Q) := by
  have H := cbCurve_tilt_row he hs hc hq hp
  simp only [cbCurveTilt, cbCurveSeries, add_mul, mul_assoc]
  exact (((((H 0 1 0 (by decide)).scale (by norm_num : (0 : ℝ) ≤ 35 / 36)).add
    ((H 0 3 1 (by decide)).scale (by norm_num : (0 : ℝ) ≤ 35 / 108))).add
    ((H 1 3 1 (by decide)).scale (by norm_num : (0 : ℝ) ≤ 35 / 72))).add
    ((H 0 5 2 (by decide)).scale (by norm_num : (0 : ℝ) ≤ 1 / 27))).add
    ((H 1 5 2 (by decide)).scale (by norm_num : (0 : ℝ) ≤ 13 / 72))

def cbCurveR (u : ℝ) := (1 - 1 / 6 ^ 2) * (1 + 2 * u / 6) / (1 - u ^ 2 / 6 ^ 2)

theorem cbCurve_quadratic {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbCurveR u ∧ cbCurveR u ≤ 35 / 36 + 35 / 108 * u + 1 / 27 * u ^ 2 ∧
      u * cbCurveR u ≤ 35 / 36 * u + 13 / 36 * u ^ 2 := by
  obtain ⟨h0, h1⟩ := hu
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hd : 0 < 1 - u ^ 2 / 6 ^ 2 := by linarith
  have hmax : cbCurveR u ≤ 4 / 3 := by
    rw [cbCurveR, div_le_iff₀ hd]
    linarith
  have he : cbCurveR u = 35 / 36 + 35 / 108 * u + cbCurveR u * u ^ 2 / 36 := by
    unfold cbCurveR
    linear_combination div_mul_cancel₀ ((1 - 1 / 6 ^ 2) * (1 + 2 * u / 6)) hd.ne'
  have hb : cbCurveR u ≤ 35 / 36 + 35 / 108 * u + 1 / 27 * u ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hmax (sq_nonneg u)]
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (by positivity)) hd.le, hb, ?_⟩
  have hl : cbCurveR u ≤ 35 / 36 + 13 / 36 * u := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl h0]

theorem cbCurve_envelope {u t d : ℝ} (ht : 0 ≤ t)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hd : d ≤ 1 + t / 12 * Real.sqrt (P * Q))
    (hs : u ≤ (1 + t / 12 * Real.sqrt (P * Q)) ^ 2 * P) :
    d * cbCurveR u * (1 + t / 12 * u / 2) ≤ cbCurveTilt P Q t := by
  let v := 1 + t / 12 * Real.sqrt (P * Q)
  have hv : 0 ≤ v := by unfold v; positivity
  have hu0 := hu.1
  obtain ⟨hr, h1, h2⟩ := cbCurve_quadratic hu
  have hs2 := pow_le_pow_left₀ hu0 hs 2
  have h3 : cbCurveR u ≤ 35 / 36 + 35 / 108 * (v ^ 2 * P) + 1 / 27 * (v ^ 2 * P) ^ 2 :=
    h1.trans (by gcongr)
  have h4 : u * cbCurveR u ≤ 35 / 36 * (v ^ 2 * P) + 13 / 36 * (v ^ 2 * P) ^ 2 :=
    h2.trans (by gcongr)
  calc
    _ ≤ v * cbCurveR u * (1 + t / 12 * u / 2) := by gcongr
    _ = v * (cbCurveR u + t / 24 * (u * cbCurveR u)) := by ring
    _ ≤ v * ((35 / 36 + 35 / 108 * (v ^ 2 * P) + 1 / 27 * (v ^ 2 * P) ^ 2) +
        t / 24 * (35 / 36 * (v ^ 2 * P) + 13 / 36 * (v ^ 2 * P) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add h3 (mul_le_mul_of_nonneg_left h4 (by positivity))) hv
    _ = _ := by
      unfold cbCurveTilt cbCurveTiltRow
      unfold v
      generalize 1 + t / 12 * Real.sqrt (P * Q) = w
      ring

/-- The spectral estimate may choose its tilted purity and inverse
trace separately at each t. Only the integrand needs to be measurable. -/
theorem cbCurve_integral_of_spectral (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i = 1)
    (hc : ∑ i, e i ^ 2 = Q / 12) (hq : Q ≤ 1) (hp : 0 ≤ P)
    (hf : Measurable f) (h : ∀ t : ℝ, 0 < t → 0 ≤ f t ∧
      ∃ u d : ℝ, u ∈ Set.Icc (0 : ℝ) 1 ∧ d ≤ 1 + t / 12 * Real.sqrt (P * Q) ∧
        u ≤ (1 + t / 12 * Real.sqrt (P * Q)) ^ 2 * P ∧
        f t ≤ d * cbCurveR u * (1 + t / 12 * u / 2) * checkerboardGaussianRayNormalizer e t) :
    CbCurveIntegral f (cbCurveSeries P Q) := by
  have hb := cbCurve_tilt he hs hc hq hp
  have hl : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), 0 ≤ f t ∧
      f t ≤ cbCurveTilt P Q t * checkerboardGaussianRayNormalizer e t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨h0, u, d, hu, hd, hσ, hle⟩ := h t ht
    have ht' := (Set.mem_Ioi.mp ht).le
    exact ⟨h0, hle.trans (mul_le_mul_of_nonneg_right (cbCurve_envelope ht' hu hd hσ)
      (cbCurve_normalizer_nonneg he ht'))⟩
  have hi : IntegrableOn f (Set.Ioi 0) := by
    apply hb.integrable.mono' hf.aestronglyMeasurable
    filter_upwards [hl] with t ht
    exact (Real.norm_of_nonneg ht.1).trans_le ht.2
  exact ⟨hi, (integral_mono_ae hi hb.integrable (hl.mono fun _ ht ↦ ht.2)).trans hb.bound⟩

end PEPSProofs.ReadoutBorn
