import PEPSProofs.CheckerboardCurveSeries

/-! First-moment control of the twelve-row curvature envelope.
For p ≥ 3 each Ward first moment is at most one eighth. No independence
between the two inputs or separate second-moment estimate is needed. -/

open MeasureTheory Finset

noncomputable section

namespace PEPSProofs.ReadoutBorn.HigherWard

variable {P Q : ℝ}

/-- In the terms containing an active purity, bound all the other
purities, including the mixed square root, by their endpoint. -/
theorem curve_inverse_le {n : ℕ} (hn : n ≤ 7) (hQ : Q ∈ Set.Icc (0 : ℝ) 1) :
    cbCurveInverse n Q ≤ cbCurveInverse n 1 := by
  unfold cbCurveInverse
  have ht (i : ℕ) (hi : i ∈ range n) : 0 < 1 - ((i : ℝ) + 1) / 12 * 1 := by
    have hi' : (i : ℝ) < 7 := by exact_mod_cast (mem_range.mp hi).trans_le hn
    linarith
  have hle (i : ℕ) : 1 - ((i : ℝ) + 1) / 12 * 1 ≤ 1 - ((i : ℝ) + 1) / 12 * Q :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hQ.2 (by positivity)) 1
  exact prod_le_prod₀ (fun i hi ↦ (inv_pos.mpr ((ht i hi).trans_le (hle i))).le)
    (fun i hi ↦ (inv_le_inv₀ ((ht i hi).trans_le (hle i)) (ht i hi)).mpr (hle i))

theorem curve_row_bounds (b m p : ℕ) (hn : b + m ≤ 6)
    (hP : P ∈ Set.Icc (0 : ℝ) 1) (hQ : Q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbCurveRow b m p P Q ∧ cbCurveRow b m p P Q ≤ P ^ p * cbCurveRow b m p 1 1 := by
  have hp := hP.1
  have hs : Real.sqrt (P * Q) ≤ 1 :=
    Real.sqrt_le_one.mpr ((mul_le_of_le_one_right hp hQ.2).trans hP.2)
  unfold cbCurveRow
  constructor
  · apply sum_nonneg
    intro i hi
    have ht := cbCurve_inverse_nonneg (n := b + i + 1) (by have := mem_range.mp hi; omega) hQ
    positivity
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hni : b + i + 1 ≤ 7 := by have := mem_range.mp hi; omega
  have hpow : P ^ p * Real.sqrt (P * Q) ^ i ≤ P ^ p := mul_le_of_le_one_right (pow_nonneg hp p) (pow_le_one₀ (Real.sqrt_nonneg _) hs)
  simp only [one_mul, one_pow, Real.sqrt_one]
  rw [mul_left_comm (P ^ p)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hpow (curve_inverse_le hni hQ)
    (cbCurve_inverse_nonneg hni hQ) (by positivity)) (by positivity)

theorem first_row (hP : P ∈ Set.Icc (0 : ℝ) 1) (hQ : Q ∈ Set.Icc (0 : ℝ) 1) :
    cbCurveRow 0 1 0 P Q ≤ 1 + Q / 11 + 3 / 55 * (P + Q) := by
  have h1 : cbCurveInverse 1 Q ≤ 1 + Q / 11 := by
    norm_num [cbCurveInverse, prod_range_succ]
    have hd : 0 < 1 - 1 / 12 * Q := by linarith [hQ.2]
    rw [inv_le_iff_one_le_mul₀ hd]
    nlinarith [hQ.1, hQ.2]
  have h2 : cbCurveInverse 2 Q ≤ 72 / 55 :=
    (curve_inverse_le (by decide) hQ).trans (by norm_num [cbCurveInverse, prod_range_succ])
  have hs : Real.sqrt (P * Q) ≤ (P + Q) / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith [hP.1, hQ.1], by nlinarith [sq_nonneg (P - Q)]⟩
  have hprod := mul_le_mul hs h2 (cbCurve_inverse_nonneg (by decide) hQ)
    (by linarith [hP.1, hQ.1])
  norm_num [cbCurveRow, sum_range_succ]
  linarith only [h1, hprod]

set_option maxHeartbeats 800000 in
private theorem remainder_endpoint :
    35 / 108 * cbCurveRow 0 3 1 1 1 + 35 / 72 * cbCurveRow 1 3 1 1 1 +
      1 / 27 * cbCurveRow 0 5 2 1 1 + 13 / 72 * cbCurveRow 1 5 2 1 1 ≤ 3 / 4 := by
  norm_num [cbCurveRow, cbCurveInverse, sum_range_succ, prod_range_succ,
    Nat.choose, Nat.factorial]

/-- Affine majorant for the five terms in the curvature calculation.
Both slope coefficients are positive and sum to one. -/
theorem curve_affine (hP : P ∈ Set.Icc (0 : ℝ) 1) (hQ : Q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbCurveSeries P Q ∧ cbCurveSeries P Q ≤ 35 / 36 + (5 / 6 * P + 1 / 6 * Q) := by
  obtain ⟨h0, _⟩ := curve_row_bounds 0 1 0 (by decide) hP hQ
  obtain ⟨h1, e1⟩ := curve_row_bounds 0 3 1 (by decide) hP hQ
  obtain ⟨h2, e2⟩ := curve_row_bounds 1 3 1 (by decide) hP hQ
  obtain ⟨h3, e3⟩ := curve_row_bounds 0 5 2 (by decide) hP hQ
  obtain ⟨h4, e4⟩ := curve_row_bounds 1 5 2 (by decide) hP hQ
  unfold cbCurveSeries
  refine ⟨by positivity, ?_⟩
  have hs : P ^ 2 ≤ P := by nlinarith [hP.1, hP.2]
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h3' := e3.trans (mul_le_mul_of_nonneg_right hs
    (curve_row_bounds 0 5 2 (by decide) hone hone).1)
  have h4' := e4.trans (mul_le_mul_of_nonneg_right hs
    (curve_row_bounds 1 5 2 (by decide) hone hone).1)
  rw [pow_one] at e1 e2
  linarith only [first_row hP hQ, e1, e2, h3', h4', hP.1, hQ.1,
    mul_le_mul_of_nonneg_left remainder_endpoint hP.1]

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  {w f g : J → Ω → ℝ}

private theorem series_measurable {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z ↦ cbCurveSeries (u z) (v z)) := by
  have h (b m p : ℕ) : Measurable (fun z ↦ cbCurveRow b m p (u z) (v z)) := by
    unfold cbCurveRow
    apply Finset.measurable_fun_sum
    intro i _
    exact measurable_const.mul (((hu.pow_const p).mul
      ((hu.mul hv).sqrt.pow_const i)).mul ((measurable_cbCurveInverse _).comp hv))
  unfold cbCurveSeries
  exact ((((measurable_const.mul (h 0 1 0)).add (measurable_const.mul (h 0 3 1))).add
    (measurable_const.mul (h 1 3 1))).add (measurable_const.mul (h 0 5 2))).add
      (measurable_const.mul (h 1 5 2))

/-- Both purities may depend on the full sample and on the same history.
The bound includes integrability even when the total weight vanishes. -/
theorem curve_first_moments (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (hf₁ : ∀ j z, f j z ∈ Set.Icc (0 : ℝ) 1)
    (hg₁ : ∀ j z, g j z ∈ Set.Icc (0 : ℝ) 1)
    (hfμ : CbCurveBound μ w f (1 / 8)) (hgμ : CbCurveBound μ w g (1 / 8)) :
    CbCurveBound μ w (fun j z ↦ cbCurveSeries (f j z) (g j z)) (79 / 72) := by
  have h1 : CbCurveBound μ w (fun _ _ ↦ 1) 1 := by
    constructor
    · simpa using hw
    simp
  have h := (h1.scale (by norm_num : (0 : ℝ) ≤ 35 / 36)).add
    (hfμ.mix hgμ (by constructor <;> norm_num : (5 / 6 : ℝ) ∈ Set.Icc (0 : ℝ) 1))
  rw [show (35 / 36 : ℝ) * 1 + 1 / 8 = 79 / 72 by norm_num] at h
  refine h.mono hw h₀ (fun j ↦ series_measurable (hf j) (hg j)) ?_
  intro j z
  simpa only [mul_one, show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num] using
    curve_affine (hf₁ j z) (hg₁ j z)

/-- Interpolate the measured inputs from two masks. Both use the original
Born weight, as does the reference purity. These are precisely the three
first-moment hypotheses in the graph application. -/
theorem curve_mixed {u v : J → Ω → ℝ}
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (hu : ∀ j, Measurable (u j)) (hv : ∀ j, Measurable (v j))
    (hf₁ : ∀ j z, f j z ∈ Set.Icc (0 : ℝ) 1)
    (hg₁ : ∀ j z, g j z ∈ Set.Icc (0 : ℝ) 1)
    (hv₁ : ∀ j z, v j z ∈ Set.Icc (0 : ℝ) 1)
    (hfμ : cbWardMass μ (fun j z ↦ f j z * w j z) ≤ 1 / 8 * cbWardMass μ w)
    (hgμ : cbWardMass μ (fun j z ↦ g j z * w j z) ≤ 1 / 8 * cbWardMass μ w)
    (hvμ : cbWardMass μ (fun j z ↦ v j z * w j z) ≤ 1 / 8 * cbWardMass μ w)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hpath : ∀ j z, 0 ≤ u j z ∧ u j z ≤ s * f j z + (1 - s) * g j z) :
    CbCurveBound μ w (fun j z ↦ cbCurveSeries (u j z) (v j z)) (79 / 72) := by
  have hb (t : J → Ω → ℝ) (ht : ∀ j, Measurable (t j))
      (hr : ∀ j z, t j z ∈ Set.Icc (0 : ℝ) 1)
      (hm : cbWardMass μ (fun j z ↦ t j z * w j z) ≤ 1 / 8 * cbWardMass μ w) :
      CbCurveBound μ w t (1 / 8) :=
    ⟨fun j ↦ (cbWard_signal (hw j) (ht j) (ae_of_all _ (hr j))).1, hm⟩
  have ha := ((hb f hf hf₁ hfμ).mix (hb g hg hg₁ hgμ) hs).mono hw h₀ hu hpath
  refine curve_first_moments hw h₀ hu hv ?_ hv₁ ha (hb v hv hv₁ hvμ)
  intro j z
  refine ⟨(hpath j z).1, (hpath j z).2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (hf₁ j z).2 hs.1,
    mul_le_mul_of_nonneg_left (hg₁ j z).2 (sub_nonneg.mpr hs.2)]

end PEPSProofs.ReadoutBorn.HigherWard
