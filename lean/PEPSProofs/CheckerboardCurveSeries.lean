import PEPSProofs.CheckerboardCurveMass

/-! The seven inverse moments of the twelve-row reference trace.
The bound is integrated against the squared input difference, without
decoupling the measured and ordinary purities. -/

open MeasureTheory Finset

noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  {w : J → Ω → ℝ}

def cbCurveInverse (n : ℕ) (q : ℝ) :=
  ∏ i ∈ range n, (1 - ((i : ℝ) + 1) / 12 * q)⁻¹

def cbCurveLinear (n : ℕ) : ℝ := inverseMomentLinear n 12
def cbCurveRemainder (n : ℕ) : ℝ := inverseMomentRemainder n 12

theorem cbCurve_linear_sum (n : ℕ) :
    ((List.range n).map fun i : ℕ ↦ ((i : ℝ) + 1) / 12).sum = cbCurveLinear n := by
  simp only [cbCurveLinear, inverseMomentLinear, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.sum_range_succ, ih]
    push_cast
    ring

theorem cbCurve_endpoint (n : ℕ) :
    cbCurveInverse n 1 = (inverseMomentEndpoint n 12 : ℝ) := by
  unfold cbCurveInverse inverseMomentEndpoint
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, List.prod_range_succ, ih, mul_inv]
    push_cast
    ring

theorem cbCurve_inverse_quad {n : ℕ} (hn : n ≤ 7) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbCurveRemainder n ∧
      cbCurveInverse n q ≤ 1 + cbCurveLinear n * q + cbCurveRemainder n * q ^ 2 := by
  let l := (List.range n).map fun i : ℕ ↦ ((i : ℝ) + 1) / 12
  have hl (a) (ha : a ∈ l) : 0 ≤ a ∧ a < 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have h : (i : ℝ) < 7 := by exact_mod_cast (List.mem_range.mp hi).trans_le hn
    constructor
    · positivity
    · linarith
  have h := reciprocalProduct_quadratic_le l hl hq.1 hq.2
  have he (x : ℝ) : (l.map fun a ↦ (1 - a * x)⁻¹).prod = cbCurveInverse n x := by
    unfold l
    rw [cbCurveInverse, show range n = (List.range n).toFinset by ext; simp,
      List.prod_toFinset _ List.nodup_range, List.map_map]
    rfl
  have he₁ := he 1
  simp only [mul_one, cbCurve_endpoint] at he₁
  dsimp only at h
  rw [he₁, he, cbCurve_linear_sum] at h
  simpa only [cbCurveRemainder, inverseMomentRemainder, cbCurveLinear, Rat.cast_sub,
    Rat.cast_one] using h

theorem cbCurve_inverse_nonneg {n : ℕ} (hn : n ≤ 7) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbCurveInverse n q := by
  apply prod_nonneg
  intro i hi
  have hi' : (i : ℝ) < 7 := by exact_mod_cast (mem_range.mp hi).trans_le hn
  exact inv_nonneg.mpr (sub_nonneg.mpr
    ((mul_le_of_le_one_right (by positivity : 0 ≤ ((i : ℝ) + 1) / 12) hq.2).trans (by linarith)))

theorem measurable_cbCurveInverse (n : ℕ) : Measurable (cbCurveInverse n) := by
  unfold cbCurveInverse
  exact Finset.measurable_fun_prod _ fun _ _ ↦ by fun_prop

variable {f g : J → Ω → ℝ}

def cbCurvePrice (n d : ℕ) :=
  cbCurveMoment d + cbCurveLinear n * cbCurveMoment (d + 1) +
    cbCurveRemainder n * cbCurveMoment (d + 2)

theorem cbCurve_term (hf : CbCurvePurity μ w f) (hg : CbCurvePurity μ w g)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z) (p i : ℕ) {n : ℕ} (hn : n ≤ 7) :
    CbCurveBound μ w (fun j z ↦ f j z ^ p * Real.sqrt (f j z * g j z) ^ i *
      cbCurveInverse n (g j z)) (cbCurvePrice n (p + i)) := by
  have hl : 0 ≤ cbCurveLinear n := by
    rw [← cbCurve_linear_sum]
    refine List.sum_nonneg fun a ha ↦ ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    positivity
  have hr := (cbCurve_inverse_quad hn (q := 0) ⟨le_rfl, zero_le_one⟩).1
  have ht := cbCurve_monomial hf hg hw h₀ p i
  have h := ((ht 0).add ((ht 1).scale hl)).add ((ht 2).scale hr)
  refine h.mono hw h₀ ?_ ?_
  · intro j
    exact (((hf.measurable j).pow_const p).mul
      (((hf.measurable j).mul (hg.measurable j)).sqrt.pow_const i)).mul
        ((measurable_cbCurveInverse n).comp (hg.measurable j))
  · intro j z
    have hb := hg.range j z
    have hpos := (hf.range j z).1
    have hpc : 0 ≤ f j z ^ p * Real.sqrt (f j z * g j z) ^ i := by positivity
    exact ⟨mul_nonneg hpc (cbCurve_inverse_nonneg hn hb),
      (mul_le_mul_of_nonneg_left (cbCurve_inverse_quad hn hb).2 hpc).trans_eq (by ring)⟩

def cbCurveMomentQ (d : ℕ) : ℚ :=
  if d = 0 then 1 else if d = 1 then 276 / 1000 else 113 / 1000

def cbCurvePriceQ (n d : ℕ) :=
  cbCurveMomentQ d + inverseMomentLinear n 12 * cbCurveMomentQ (d + 1) +
    inverseMomentRemainder n 12 * cbCurveMomentQ (d + 2)

theorem cbCurve_cast_price (n d : ℕ) : (cbCurvePriceQ n d : ℝ) = cbCurvePrice n d := by
  unfold cbCurvePriceQ cbCurvePrice cbCurveMomentQ cbCurveMoment cbCurveLinear cbCurveRemainder
  simp only [apply_ite Rat.cast, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one]

/-- Binomial expansion of a^b v^m P^p after integrating a^n against
the Laplace mass of the ordinary input. -/
def cbCurveRow (b m p : ℕ) (P Q : ℝ) :=
  ∑ i ∈ range (m + 1), ((m.choose i : ℝ) * (b + i).factorial / 12 ^ (b + i)) *
    (P ^ p * Real.sqrt (P * Q) ^ i * cbCurveInverse (b + i + 1) Q)

def cbCurveRowPrice (b m p : ℕ) : ℚ :=
  ∑ i ∈ range (m + 1), ((m.choose i : ℚ) * (b + i).factorial / 12 ^ (b + i)) *
    cbCurvePriceQ (b + i + 1) (p + i)

theorem cbCurve_row (hf : CbCurvePurity μ w f) (hg : CbCurvePurity μ w g)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z) (b m p : ℕ) (hn : b + m ≤ 6) :
    CbCurveBound μ w (fun j z ↦ cbCurveRow b m p (f j z) (g j z)) (cbCurveRowPrice b m p : ℝ) := by
  simp only [cbCurveRow, cbCurveRowPrice, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast, cbCurve_cast_price]
  apply CbCurveBound.sum
  intro i hi
  have hp : b + i + 1 ≤ 7 := by have := mem_range.mp hi; omega
  exact (cbCurve_term hf hg hw h₀ p i hp).scale (by positivity)

def cbCurveSeries (P Q : ℝ) :=
  35 / 36 * cbCurveRow 0 1 0 P Q + 35 / 108 * cbCurveRow 0 3 1 P Q +
    35 / 72 * cbCurveRow 1 3 1 P Q + 1 / 27 * cbCurveRow 0 5 2 P Q +
    13 / 72 * cbCurveRow 1 5 2 P Q

theorem cbCurve_series_price :
    35 / 36 * cbCurveRowPrice 0 1 0 + 35 / 108 * cbCurveRowPrice 0 3 1 +
    35 / 72 * cbCurveRowPrice 1 3 1 + 1 / 27 * cbCurveRowPrice 0 5 2 +
    13 / 72 * cbCurveRowPrice 1 5 2 = blackCurvaturePrice 6 12 (276 / 1000) (113 / 1000) := by
  decide +kernel

theorem cbCurve_series_bound (hf : CbCurvePurity μ w f) (hg : CbCurvePurity μ w g)
    (hw : ∀ j, Integrable (w j) μ) (h₀ : ∀ j z, 0 ≤ w j z) :
    CbCurveBound μ w (fun j z ↦ cbCurveSeries (f j z) (g j z)) (5025311 / 4320000) := by
  have he := congrArg (fun a : ℚ ↦ (a : ℝ))
    (cbCurve_series_price.trans singletonCurvature_prices.2.1)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at he
  rw [← he]
  have h := cbCurve_row hf hg hw h₀
  unfold cbCurveSeries
  refine CbCurveBound.add (CbCurveBound.add (CbCurveBound.add (CbCurveBound.add ?_ ?_) ?_) ?_) ?_
  · exact (h 0 1 0 (by decide)).scale (by norm_num)
  · exact (h 0 3 1 (by decide)).scale (by norm_num)
  · exact (h 1 3 1 (by decide)).scale (by norm_num)
  · exact (h 0 5 2 (by decide)).scale (by norm_num)
  · exact (h 1 5 2 (by decide)).scale (by norm_num)

end PEPSProofs.ReadoutBorn
