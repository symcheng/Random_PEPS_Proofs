module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Finite importance sampling in `prop:sampling` and the Cauchy–Schwarz
step of `thm:phase`. The latter takes the input moments as hypotheses. -/

@[expose] public section

namespace PEPSProofs

open scoped BigOperators
open MeasureTheory

noncomputable def absoluteSum {ι : Type*} [Fintype ι] (w : ι → ℂ) : ℝ :=
  ∑ i, ‖w i‖

noncomputable def importanceSecondMoment {ι : Type*} [Fintype ι] (w : ι → ℂ) (q : ι → ℝ) : ℝ :=
  ∑ i, ‖w i‖ ^ 2 / q i

/-- Zero-mass terms are allowed exactly where the weight is zero. -/
theorem importance_second_moment_lower_bound {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hsupport : ∀ i, w i ≠ 0 → 0 < q i) (hmass : ∑ i, q i = 1) :
    absoluteSum w ^ 2 ≤ importanceSecondMoment w q := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ)
    (Finset.univ : Finset ι) (r := fun i ↦ ‖w i‖)
    (f := fun i ↦ ‖w i‖ ^ 2 / q i) (g := q)
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hq i)) (fun i _ ↦ hq i)
    (fun i _ ↦ by
      by_cases hw : w i = 0
      · simp [hw]
      · rw [div_mul_cancel₀ _ (hsupport i hw).ne'])
  simpa only [hmass, mul_one, absoluteSum, importanceSecondMoment] using hc

/-- The ideal proposal attains the lower bound, including for weights equal to zero. -/
theorem importance_second_moment_ideal {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (hA : 0 < absoluteSum w) :
    importanceSecondMoment w (fun i ↦ ‖w i‖ / absoluteSum w) = absoluteSum w ^ 2 := by
  calc
    _ = ∑ i, ‖w i‖ * absoluteSum w := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ‖w i‖ = 0
      · simp [h]
      · field_simp
    _ = _ := by rw [← Finset.sum_mul, ← absoluteSum, pow_two]

/-- The RMS lower bound of `prop:sampling` after using variance additivity
for the mean of independent samples. Here `z` is the positive exact sum. -/
theorem importance_relative_variance {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hsupport : ∀ i, w i ≠ 0 → 0 < q i) (hmass : ∑ i, q i = 1)
    (z : ℝ) (hz : 0 < z) (samples : ℕ) :
    ((z / absoluteSum w)⁻¹ ^ 2 - 1) / samples ≤
      (importanceSecondMoment w q - z ^ 2) / z ^ 2 / samples := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [inv_div]
  have heq : (absoluteSum w / z) ^ 2 - 1 = (absoluteSum w ^ 2 - z ^ 2) / z ^ 2 := by
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (importance_second_moment_lower_bound w q hq hsupport hmass) _)
    (sq_nonneg z)

/-- Phase cancellation from the first moment of `Z` and the reciprocal
first moment of `Z_abs`. Proving these estimates for random PEPS is a separate step. -/
theorem phase_from_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z absZ : Ω → ℝ)
    (hz : 0 ≤ᵐ[μ] z) (ha : ∀ᵐ ω ∂μ, 0 < absZ ω)
    (hzi : Integrable z μ) (hai : Integrable (fun ω ↦ (absZ ω)⁻¹) μ) :
    (∫ ω, Real.sqrt (z ω / absZ ω) ∂μ) ≤
      Real.sqrt (∫ ω, z ω ∂μ) * Real.sqrt (∫ ω, (absZ ω)⁻¹ ∂μ) := by
  let f := fun ω ↦ Real.sqrt (z ω)
  let g := fun ω ↦ Real.sqrt ((absZ ω)⁻¹)
  have hf_sq : (fun ω ↦ f ω ^ 2) =ᵐ[μ] z := by
    filter_upwards [hz] with ω hω using Real.sq_sqrt hω
  have hg_sq : (fun ω ↦ g ω ^ 2) =ᵐ[μ] fun ω ↦ (absZ ω)⁻¹ := by
    filter_upwards [ha] with ω hω using Real.sq_sqrt (inv_nonneg.mpr hω.le)
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hzi.aestronglyMeasurable)).mpr
    (hzi.congr hf_sq.symm)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hai.aestronglyMeasurable)).mpr
    (hai.congr hg_sq.symm)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := f) (g := g)
    (ae_of_all μ (fun ω ↦ Real.sqrt_nonneg (z ω)))
    (ae_of_all μ (fun ω ↦ Real.sqrt_nonneg ((absZ ω)⁻¹)))
    (by simpa using hf) (by simpa using hg)
  have hfg : (fun ω ↦ Real.sqrt (z ω / absZ ω)) =ᵐ[μ] fun ω ↦ f ω * g ω := by
    filter_upwards [hz] with ω hω
    exact Real.sqrt_mul hω _
  rw [integral_congr_ae hfg]
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, integral_congr_ae hf_sq,
    integral_congr_ae hg_sq] using hh

/-- The exact finite-graph phase bound once the two PEPS moment estimates are supplied. -/
theorem phase_finite_graph_from_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z absZ : Ω → ℝ)
    (hz : 0 ≤ᵐ[μ] z) (ha : ∀ᵐ ω ∂μ, 0 < absZ ω)
    (hzi : Integrable z μ) (hai : Integrable (fun ω ↦ (absZ ω)⁻¹) μ)
    (vertices edges : ℕ) {d : ℝ} (hd : 0 < d)
    (hz_moment : (∫ ω, z ω ∂μ) = 2 ^ vertices * d ^ edges)
    (ha_moment : (∫ ω, (absZ ω)⁻¹ ∂μ) ≤ (Real.pi / 2) ^ vertices / d ^ (2 * edges)) :
    (∫ ω, Real.sqrt (z ω / absZ ω) ∂μ) ≤ Real.sqrt (Real.pi ^ vertices / d ^ edges) := by
  calc
    _ ≤ Real.sqrt (∫ ω, z ω ∂μ) * Real.sqrt (∫ ω, (absZ ω)⁻¹ ∂μ) :=
      phase_from_moments μ z absZ hz ha hzi hai
    _ ≤ Real.sqrt (2 ^ vertices * d ^ edges) *
        Real.sqrt ((Real.pi / 2) ^ vertices / d ^ (2 * edges)) := by
      rw [hz_moment]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha_moment) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) ^ vertices * d ^ edges)]
      congr 1
      rw [div_pow, Nat.mul_comm 2 edges, pow_mul, pow_two (d ^ edges)]
      have hd' : d ^ edges ≠ 0 := pow_ne_zero _ hd.ne'
      field_simp

/-- The square-torus tail in `eq:phaseprob` from the two moment estimates.
The number of edges on the torus is twice its number of vertices. -/
theorem phase_torus_tail_from_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z absZ : Ω → ℝ)
    (hz : 0 ≤ᵐ[μ] z) (ha : ∀ᵐ ω ∂μ, 0 < absZ ω)
    (hle : ∀ᵐ ω ∂μ, z ω ≤ absZ ω)
    (hzi : Integrable z μ) (hai : Integrable (fun ω ↦ (absZ ω)⁻¹) μ)
    (vertices : ℕ) {d : ℝ} (hd : 0 < d)
    (hz_moment : (∫ ω, z ω ∂μ) = 2 ^ vertices * d ^ (2 * vertices))
    (ha_moment :
      (∫ ω, (absZ ω)⁻¹ ∂μ) ≤ (Real.pi / 2) ^ vertices / d ^ (2 * (2 * vertices))) :
    let γ := Real.log (d ^ 2 / Real.pi)
    μ.real {ω | z ω / absZ ω > Real.exp (-(γ * vertices) / 2)} ≤
      Real.exp (-(γ * vertices) / 4) := by
  let γ := Real.log (d ^ 2 / Real.pi)
  change μ.real {ω | z ω / absZ ω > Real.exp (-(γ * vertices) / 2)} ≤
    Real.exp (-(γ * vertices) / 4)
  let s := fun ω ↦ Real.sqrt (z ω / absZ ω)
  have hs : Integrable s μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (hzi.aestronglyMeasurable.mul hai.aestronglyMeasurable)) ?_
    filter_upwards [ha, hle] with ω hω hza
    have hratio : z ω / absZ ω ≤ 1 := (div_le_one hω).mpr hza
    simpa only [s, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_one] using
      Real.sqrt_le_sqrt hratio
  have hmean : (∫ ω, s ω ∂μ) ≤ Real.exp (-(γ * vertices) / 2) := by
    refine (phase_finite_graph_from_moments μ z absZ hz ha hzi hai vertices
      (2 * vertices) hd hz_moment ha_moment).trans_eq ?_
    rw [pow_mul, ← div_pow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
      Real.log_pow]
    unfold γ
    rw [Real.log_div Real.pi_ne_zero (by positivity),
      Real.log_div (by positivity) Real.pi_ne_zero]
    congr 1
    ring
  let cutoff := Real.exp (-(γ * vertices) / 4)
  have hcutoff : 0 < cutoff := Real.exp_pos _
  have hsqrt : Real.sqrt (Real.exp (-(γ * vertices) / 2)) = cutoff := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    unfold cutoff
    congr 1
    ring
  have hsubset : {ω | z ω / absZ ω > Real.exp (-(γ * vertices) / 2)} ⊆ {ω | cutoff ≤ s ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact hsqrt ▸ Real.sqrt_le_sqrt hω.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω ↦ Real.sqrt_nonneg (z ω / absZ ω))) hs cutoff
  apply (mul_le_mul_iff_right₀ hcutoff).mp
  calc
    cutoff * μ.real {ω | z ω / absZ ω > Real.exp (-(γ * vertices) / 2)} ≤
      cutoff * μ.real {ω | cutoff ≤ s ω} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsubset) hcutoff.le
    _ ≤ Real.exp (-(γ * vertices) / 2) := hmarkov.trans hmean
    _ = cutoff * Real.exp (-(γ * vertices) / 4) := by
      unfold cutoff
      rw [← Real.exp_add]
      congr 1
      ring

end PEPSProofs
