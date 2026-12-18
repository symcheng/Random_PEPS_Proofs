import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact integrated bounds in fd:eq:checker6hardblack. We replace
the interval grid by two polynomial majorants, tight at 1/10 and 1/6.
The input purity bounds are used separately from the Gaussian estimate. -/

open MeasureTheory
noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The matrix factor has a = 0. The scalar factor uses a = 7/3
from the six-fold repeated spectrum. -/
def cbWardFactor (a x : ℝ) := (1 + a * x / (1 + x)) / ((1 - x) * (1 - 2 * x))

def cbWardTail (a x : ℝ) :=
  3 / (1 - x) + 4 / ((1 - x) * (1 - 2 * x)) +
    a * (2 / (1 - 2 * x) + x / ((1 - x ^ 2) * (1 - 2 * x)))

theorem cbWard_expansion (a : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 6)) :
    cbWardFactor a x = 1 + (3 + a) * x + cbWardTail a x * x ^ 2 := by
  obtain ⟨hl, hu⟩ := hx
  have h₁ : 0 < 1 - x := by linarith
  have h₂ : 0 < 1 - 2 * x := by linarith
  have h₃ : 0 < 1 - x ^ 2 := by nlinarith
  unfold cbWardFactor cbWardTail
  have h₄ : 0 < 1 - x * 2 := by linarith
  field_simp [h₁.ne', h₂.ne', h₃.ne', h₄.ne']
  ring

theorem cbWard_tail_mono {a x z : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : x ≤ z)
    (hz : z ≤ 1 / 6) : 0 ≤ cbWardTail a x ∧ cbWardTail a x ≤ cbWardTail a z := by
  have hx₁ : 0 < 1 - x := by linarith
  have hx₂ : 0 < 1 - 2 * x := by linarith
  have hx₃ : 0 < 1 - x ^ 2 := by nlinarith
  have hz₁ : 0 < 1 - z := by linarith
  have hz₂ : 0 < 1 - 2 * z := by linarith
  have hz₃ : 0 < 1 - z ^ 2 := by nlinarith
  unfold cbWardTail
  constructor
  · positivity
  · gcongr
    exact hx.trans h

def cbWardMajorant (keep : Bool) (x : ℝ) :=
  if keep then (6869 + 10120 * x + 111900 * x ^ 2) / 6480
  else (162631 + 409880 * x + 4388100 * x ^ 2) / 147015

def cbWardCorrection (keep : Bool) : ℝ := if keep then 0 else 7 / 3

/-- Two quadratic majorants obtained by matching the value and slope
at 1/10 and the value at the upper endpoint 1/6. -/
theorem cbWard_majorant (keep : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 6)) :
    cbWardFactor (cbWardCorrection keep) x ≤ cbWardMajorant keep x := by
  obtain ⟨hl, hu⟩ := hx
  have hd := mul_pos (show 0 < 1 - x by linarith) (show 0 < 1 - 2 * x by linarith)
  have hn := mul_nonneg (show 0 ≤ 1 - 6 * x by linarith) (sq_nonneg (10 * x - 1))
  cases keep
  · simp only [cbWardFactor, cbWardCorrection, cbWardMajorant, Bool.false_eq_true, ite_false]
    rw [div_le_iff₀ hd, ← le_sub_iff_add_le', div_le_iff₀ (by positivity : (0 : ℝ) < 1 + x)]
    linarith only [mul_nonneg hn (show 0 ≤ 15616 + 584 * x - 14627 * x ^ 2 by nlinarith)]
  · simp only [cbWardFactor, cbWardCorrection, cbWardMajorant, ite_true, zero_mul, zero_div, add_zero]
    rw [div_le_iff₀ hd]
    linarith only [mul_nonneg hn (show 0 ≤ 389 - 373 * x by linarith)]

def cbWardZeta (θ : ℝ) := (1 + θ ^ 2) / 12

theorem cbWard_zeta_range {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) :
    cbWardZeta θ ∈ Set.Icc (0 : ℝ) (1 / 6) := by
  unfold cbWardZeta
  exact ⟨by positivity, by nlinarith [h.1, h.2]⟩

private theorem cbWard_quartic (a b c : ℝ) :
    (∫ θ in (0 : ℝ)..1, a + b * θ ^ 2 + c * θ ^ 4) = a + b / 3 + c / 5 := by
  have ha : Continuous (fun _ : ℝ ↦ a) := continuous_const
  have hb : Continuous (fun θ : ℝ ↦ b * θ ^ 2) := by fun_prop
  have hc : Continuous (fun θ : ℝ ↦ c * θ ^ 4) := by fun_prop
  rw [intervalIntegral.integral_add ((show Continuous (fun θ : ℝ ↦ a + b * θ ^ 2) from ha.add hb).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  ring

def cbWardAverage (keep : Bool) (θ : ℝ) :=
  let z := cbWardZeta θ
  let b := 3 + cbWardCorrection keep
  1 + b * z * (276 / 1000) + (cbWardMajorant keep z - 1 - b * z) * (113 / 1000)

def cbWardRow (keep : Bool) : ℝ := if keep then 35 / 36 else 1 / 6

def cbWardPrice (keep : Bool) : ℝ :=
  if keep then 4180757 / 3888000 else 5289521 / 26730000

theorem cbWard_average_continuous (keep : Bool) : Continuous (cbWardAverage keep) := by
  unfold cbWardAverage
  cases keep <;> simp [cbWardMajorant, cbWardZeta] <;> fun_prop

theorem cbWard_price (keep : Bool) :
    cbWardRow keep * (∫ θ in (0 : ℝ)..1, cbWardAverage keep θ) = cbWardPrice keep := by
  cases keep
  · have e (θ : ℝ) : cbWardAverage false θ = 2000798051 / 1764180000 +
        8558801 / 58806000 * θ ^ 2 + 1652851 / 70567200 * θ ^ 4 := by
      norm_num [cbWardAverage, cbWardCorrection, cbWardMajorant, cbWardZeta]
      ring
    simp_rw [e]
    rw [cbWard_quartic]
    norm_num [cbWardPrice, cbWardRow]
  · have e (θ : ℝ) : cbWardAverage true θ = 83653489 / 77760000 +
        213991 / 2592000 * θ ^ 2 + 42149 / 3110400 * θ ^ 4 := by
      norm_num [cbWardAverage, cbWardCorrection, cbWardMajorant, cbWardZeta]
      ring
    simp_rw [e]
    rw [cbWard_quartic]
    norm_num [cbWardPrice, cbWardRow]

theorem cbWard_hardBlack :
    cbWardPrice true < 10753 / 10000 ∧ cbWardPrice false < 1979 / 10000 := by
  norm_num [cbWardPrice]

def cbWardLeft (θ : ℝ) := (θ + θ ^ 2) / 12
def cbWardRight (θ : ℝ) := (1 - θ) / 12

theorem cbWard_weights {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cbWardLeft θ ∧ 0 ≤ cbWardRight θ ∧
      cbWardLeft θ + cbWardRight θ = cbWardZeta θ := by
  obtain ⟨hl, hu⟩ := hθ
  unfold cbWardLeft cbWardRight cbWardZeta
  exact ⟨by positivity, by linarith, by ring⟩

def cbWardEnvelope (keep : Bool) (θ w m n r s : ℝ) :=
  w + (3 + cbWardCorrection keep) * (cbWardLeft θ * m + cbWardRight θ * n) +
    (cbWardTail (cbWardCorrection keep) (cbWardZeta θ) * cbWardZeta θ) *
      (cbWardLeft θ * r + cbWardRight θ * s)

theorem cbWard_mixture (keep : Bool) {θ p t u w : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hw : 0 ≤ w) (ht : t ≤ 1) (hu : u ≤ 1) (hp : 0 ≤ p)
    (hm : p ≤ cbWardLeft θ * t + cbWardRight θ * u) :
    cbWardFactor (cbWardCorrection keep) p * w ≤
      cbWardEnvelope keep θ w (t * w) (u * w) (t ^ 2 * w) (u ^ 2 * w) := by
  obtain ⟨hl, hr, he⟩ := cbWard_weights hθ
  obtain ⟨hz, hz'⟩ := cbWard_zeta_range hθ
  have hpz : p ≤ cbWardZeta θ := by
    rw [← he]
    exact hm.trans (add_le_add (mul_le_of_le_one_right hl ht) (mul_le_of_le_one_right hr hu))
  have hs : p ^ 2 ≤ cbWardZeta θ * (cbWardLeft θ * t ^ 2 + cbWardRight θ * u ^ 2) := by
    rw [← he]
    refine (pow_le_pow_left₀ hp hm 2).trans ?_
    linarith only [mul_nonneg (mul_nonneg hl hr) (sq_nonneg (t - u))]
  have ha : 0 ≤ cbWardCorrection keep := by cases keep <;> norm_num [cbWardCorrection]
  obtain ⟨hn, hle⟩ := cbWard_tail_mono ha hp hpz hz'
  rw [cbWard_expansion _ ⟨hp, hpz.trans hz'⟩]
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 3 + cbWardCorrection keep by positivity)
  have h₂ := mul_le_mul hle hs (sq_nonneg p) (hn.trans hle)
  refine (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl h₁) h₂) hw).trans_eq ?_
  unfold cbWardEnvelope
  ring

/-- A pair of purity moments is sufficient if its combined contribution
fits the same polynomial for each of the two readouts. -/
def CbWardRates (first second : ℝ) : Prop :=
  0 ≤ second ∧ ∀ (keep : Bool) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    let z := cbWardZeta θ
    let b := 3 + cbWardCorrection keep
    1 + b * z * first + (cbWardMajorant keep z - 1 - b * z) * second ≤ cbWardAverage keep θ

theorem cbWard_qubit_rates : CbWardRates (276 / 1000) (113 / 1000) := by
  exact ⟨by norm_num, fun _ _ _ ↦ le_rfl⟩

/-- The higher-row first moment saves enough to allow the same
upper bound on the second moment. -/
theorem cbWard_higher_rates : CbWardRates (1 / 8) (1 / 8) := by
  refine ⟨by norm_num, ?_⟩
  intro keep θ hθ z b
  have hz : 1 / 12 ≤ z := by
    unfold z cbWardZeta
    nlinarith [sq_nonneg θ]
  have h₂ : z ≤ 1 / 6 := (cbWard_zeta_range hθ).2
  change 1 + b * z * _ + (cbWardMajorant keep z - 1 - b * z) * _ ≤
    1 + b * z * (276 / 1000) + (cbWardMajorant keep z - 1 - b * z) * (113 / 1000)
  cases keep <;> norm_num [b, cbWardCorrection, cbWardMajorant] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h₂)]

theorem cbWard_envelope_rates (keep : Bool) {first second : ℝ}
    (hc : CbWardRates first second) {θ w m n r s : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hw : 0 ≤ w) (hm : m ≤ first * w) (hn : n ≤ first * w)
    (hr : r ≤ second * w) (hs : s ≤ second * w) :
    cbWardEnvelope keep θ w m n r s ≤ cbWardAverage keep θ * w := by
  let a := cbWardCorrection keep
  let z := cbWardZeta θ
  have ha : 0 ≤ a := by unfold a; cases keep <;> norm_num [cbWardCorrection]
  have hz : z ∈ Set.Icc (0 : ℝ) (1 / 6) := cbWard_zeta_range hθ
  have ht := (cbWard_tail_mono ha hz.1 le_rfl hz.2).1
  obtain ⟨hl, hu, he⟩ := cbWard_weights hθ
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hm hl) (mul_le_mul_of_nonneg_left hn hu))
    (show 0 ≤ 3 + a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hr hl) (mul_le_mul_of_nonneg_left hs hu))
    (mul_nonneg ht hz.1)
  refine (add_le_add (add_le_add le_rfl h₁) h₂).trans ?_
  rw [← add_mul, ← add_mul, he]
  have heq := cbWard_expansion a hz
  have hp : 1 + (3 + a) * z + cbWardTail a z * z ^ 2 ≤ cbWardMajorant keep z :=
    heq.ge.trans (cbWard_majorant keep hz)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc.2 keep θ hθ) hw)
  change w + (3 + a) * (z * _) + cbWardTail a z * z * (z * _) ≤
    (1 + (3 + a) * z * first + (cbWardMajorant keep z - 1 - (3 + a) * z) * second) * w
  linarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg hc.1 hw)]

theorem cbWard_envelope_le (keep : Bool) {θ w m n r s : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hw : 0 ≤ w) (hm : m ≤ 276 / 1000 * w) (hn : n ≤ 276 / 1000 * w)
    (hr : r ≤ 113 / 1000 * w) (hs : s ≤ 113 / 1000 * w) :
    cbWardEnvelope keep θ w m n r s ≤ cbWardAverage keep θ * w := by
  exact cbWard_envelope_rates keep cbWard_qubit_rates hθ hw hm hn hr hs

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- Sum before the common normalization by the number of histories. -/
def cbWardMass (μ : Measure Ω) (w : J → Ω → ℝ) := ∑ j, ∫ z, w j z ∂μ

def cbWardMomentBounds (first second : ℝ) (μ : Measure Ω) (w t : J → Ω → ℝ) : Prop :=
  cbWardMass μ (fun j z ↦ t j z * w j z) ≤ first * cbWardMass μ w ∧
  cbWardMass μ (fun j z ↦ (t j z) ^ 2 * w j z) ≤ second * cbWardMass μ w

abbrev cbWardPurityBounds (μ : Measure Ω) (w t : J → Ω → ℝ) : Prop :=
  cbWardMomentBounds (276 / 1000) (113 / 1000) μ w t

theorem cbWard_higher_moments {μ : Measure Ω} {w t : J → Ω → ℝ}
    (h : ∀ j,
      (∫ z, t j z * w j z ∂μ) ≤ 1 / 8 * ∫ z, w j z ∂μ ∧
      (∫ z, t j z ^ 2 * w j z ∂μ) ≤ 1 / 8 * ∫ z, w j z ∂μ) :
    cbWardMomentBounds (1 / 8) (1 / 8) μ w t := by
  unfold cbWardMomentBounds cbWardMass
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (h j).1, Finset.sum_le_sum fun j _ ↦ (h j).2⟩

theorem cbWard_integral_envelope (μ : Measure Ω) (keep : Bool) (θ : ℝ)
    {w m n r s : Ω → ℝ} (hw : Integrable w μ) (hm : Integrable m μ)
    (hn : Integrable n μ) (hr : Integrable r μ) (hs : Integrable s μ) :
    let g := fun z ↦ cbWardEnvelope keep θ (w z) (m z) (n z) (r z) (s z)
    Integrable g μ ∧ (∫ z, g z ∂μ) = cbWardEnvelope keep θ (∫ z, w z ∂μ)
      (∫ z, m z ∂μ) (∫ z, n z ∂μ) (∫ z, r z ∂μ) (∫ z, s z ∂μ) := by
  let b := 3 + cbWardCorrection keep
  let d := cbWardTail (cbWardCorrection keep) (cbWardZeta θ) * cbWardZeta θ
  have h₁ := (hm.const_mul (cbWardLeft θ)).add (hn.const_mul (cbWardRight θ))
  have h₂ := (hr.const_mul (cbWardLeft θ)).add (hs.const_mul (cbWardRight θ))
  have h₃ : Integrable (fun z ↦ w z + b * (cbWardLeft θ * m z + cbWardRight θ * n z)) μ :=
    hw.add (h₁.const_mul b)
  have h₄ : Integrable (fun z ↦ d * (cbWardLeft θ * r z + cbWardRight θ * s z)) μ :=
    h₂.const_mul d
  refine ⟨h₃.add h₄, ?_⟩
  dsimp only [cbWardEnvelope]
  rw [integral_add h₃ h₄, integral_add hw (show Integrable (fun z ↦ b * (cbWardLeft θ * m z +
      cbWardRight θ * n z)) μ from h₁.const_mul b),
    integral_const_mul, integral_add (hm.const_mul _) (hn.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_add (hr.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]

theorem cbWard_signal {μ : Measure Ω} {w t : Ω → ℝ}
    (hw : Integrable w μ) (ht : Measurable t) (hb : ∀ᵐ z ∂μ, t z ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun z ↦ t z * w z) μ ∧ Integrable (fun z ↦ t z ^ 2 * w z) μ := by
  constructor
  · apply hw.bdd_mul ht.aestronglyMeasurable (c := 1)
    filter_upwards [hb] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  · apply hw.bdd_mul (ht.pow_const 2).aestronglyMeasurable (c := 1)
    filter_upwards [hb] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hz.1 hz.2

theorem cbWard_factor_compare (μ : Measure Ω) (keep : Bool) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {w t u p : Ω → ℝ} (hw : Integrable w μ)
    (h₀ : ∀ z, 0 ≤ w z) (ht : Measurable t) (hu : Measurable u) (hp : Measurable p)
    (ht₁ : ∀ᵐ z ∂μ, t z ∈ Set.Icc (0 : ℝ) 1) (hu₁ : ∀ᵐ z ∂μ, u z ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ z, 0 ≤ p z ∧ p z ≤ cbWardLeft θ * t z + cbWardRight θ * u z) :
    Integrable (fun z ↦ cbWardFactor (cbWardCorrection keep) (p z) * w z) μ ∧
    (∫ z, cbWardFactor (cbWardCorrection keep) (p z) * w z ∂μ) ≤
      cbWardEnvelope keep θ (∫ z, w z ∂μ) (∫ z, t z * w z ∂μ) (∫ z, u z * w z ∂μ)
        (∫ z, t z ^ 2 * w z ∂μ) (∫ z, u z ^ 2 * w z ∂μ) := by
  obtain ⟨ht', ht''⟩ := cbWard_signal hw ht ht₁
  obtain ⟨hu', hu''⟩ := cbWard_signal hw hu hu₁
  obtain ⟨hi, he⟩ := cbWard_integral_envelope μ keep θ hw ht' hu' ht'' hu''
  let F (z) := cbWardFactor (cbWardCorrection keep) (p z) * w z
  have hl : ∀ᵐ z ∂μ, 0 ≤ F z ∧ F z ≤ cbWardEnvelope keep θ (w z) (t z * w z)
      (u z * w z) (t z ^ 2 * w z) (u z ^ 2 * w z) := by
    filter_upwards [ht₁, hu₁] with z htz huz
    obtain ⟨hp₀, hpu⟩ := hm z
    refine ⟨mul_nonneg ?_ (h₀ z), cbWard_mixture keep hθ (h₀ z) htz.2 huz.2 hp₀ hpu⟩
    obtain ⟨hl, hr, hsum⟩ := cbWard_weights hθ
    have hz := hpu.trans (add_le_add (mul_le_of_le_one_right hl htz.2)
      (mul_le_of_le_one_right hr huz.2))
    rw [hsum] at hz
    have hp₁ := hz.trans (cbWard_zeta_range hθ).2
    have ha : 0 ≤ cbWardCorrection keep := by cases keep <;> norm_num [cbWardCorrection]
    unfold cbWardFactor
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have hF : Integrable F μ := by
    have hm' : Measurable (fun z ↦ cbWardFactor (cbWardCorrection keep) (p z)) := by
      unfold cbWardFactor
      fun_prop
    apply hi.mono' (hm'.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    filter_upwards [hl] with z hz
    exact (Real.norm_of_nonneg hz.1).le.trans hz.2
  exact ⟨hF, (integral_mono_ae hF hi (hl.mono fun _ h ↦ h.2)).trans_eq he⟩

theorem cbWard_mass_bound (μ : Measure Ω) (keep : Bool) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {w t u p : J → Ω → ℝ} (hw : ∀ j, Integrable (w j) μ)
    (h₀ : ∀ j z, 0 ≤ w j z) (ht : ∀ j, Measurable (t j)) (hu : ∀ j, Measurable (u j))
    (hp : ∀ j, Measurable (p j))
    (ht₁ : ∀ j, ∀ᵐ z ∂μ, t j z ∈ Set.Icc (0 : ℝ) 1)
    (hu₁ : ∀ j, ∀ᵐ z ∂μ, u j z ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ j z, 0 ≤ p j z ∧ p j z ≤ cbWardLeft θ * t j z + cbWardRight θ * u j z)
    {first second : ℝ} (hc : CbWardRates first second)
    (hT : cbWardMomentBounds first second μ w t) (hU : cbWardMomentBounds first second μ w u) :
    cbWardMass μ (fun j z ↦ cbWardFactor (cbWardCorrection keep) (p j z) * w j z) ≤
      cbWardAverage keep θ * cbWardMass μ w := by
  have hn : 0 ≤ cbWardMass μ w :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg (h₀ j)
  refine le_trans ?_ (cbWard_envelope_rates keep hc hθ hn hT.1 hU.1 hT.2 hU.2)
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    (cbWard_factor_compare μ keep hθ (hw j) (h₀ j) (ht j) (hu j) (hp j) (ht₁ j) (hu₁ j)
      (hm j)).2
  simp only [cbWardEnvelope, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h

theorem cbWard_integrate (keep : Bool) {L : ℝ → ℝ} {C : ℝ}
    (hi : IntervalIntegrable L volume 0 1)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1, L θ ≤ cbWardRow keep * (cbWardAverage keep θ * C)) :
    (∫ θ in (0 : ℝ)..1, L θ) ≤ cbWardPrice keep * C := by
  have hc : Continuous (fun θ ↦ cbWardRow keep * (cbWardAverage keep θ * C)) :=
    continuous_const.mul ((cbWard_average_continuous keep).mul continuous_const)
  refine (intervalIntegral.integral_mono_on zero_le_one hi
    (hc.intervalIntegrable _ _) h).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    ← mul_assoc, cbWard_price]

end PEPSProofs.ReadoutBorn
