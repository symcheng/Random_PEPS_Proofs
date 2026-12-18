import PEPSProofs.AmplitudeFinitePowersFixed
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Taylor cancellation at zero from the actual integer sequence of bond dimensions. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open FormalMultilinearSeries

theorem inverse_dimension :
    Tendsto (fun D : ℕ ↦ (D : ℝ)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem vanishing_coefficient {a : ℂ} {C : ℝ} {n : ℕ}
    (h : ∀ᶠ D : ℕ in atTop, ((D : ℝ)⁻¹) ^ n * ‖a‖ ≤ C * ((D : ℝ)⁻¹) ^ (n + 1)) :
    a = 0 := by
  have he : ∀ᶠ D : ℕ in atTop, ‖a‖ ≤ C * (D : ℝ)⁻¹ := by
    filter_upwards [h, eventually_gt_atTop 0] with D hd hD
    rw [pow_succ, mul_left_comm] at hd
    exact le_of_mul_le_mul_left hd (by positivity)
  have ht : Tendsto (fun D : ℕ ↦ C * (D : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using inverse_dimension.const_mul C
  exact norm_le_zero_iff.mp (ge_of_tendsto ht he)

theorem first_survivor (P : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ)
    (hz : ∀ i < n, P.coeff i = 0) (z : ℂ) :
    P.partialSum (n + 1) z = z ^ n * P.coeff n := by
  rw [partialSum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, apply_eq_pow_smul_coeff, smul_eq_mul]
  intro i hi
  rw [apply_eq_pow_smul_coeff, hz i (Finset.mem_range.mp hi), smul_zero]

theorem coefficients_of_inverse_bound {F : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ}
    (ha : HasFPowerSeriesAt F P 0) {h : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ᶠ D : ℕ in atTop, ‖F (((D : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ B * (D : ℝ)⁻¹ ^ h) :
    ∀ n < h, P.coeff n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨C, hc⟩ := (ha.isBigO_sub_partialSum_pow (n + 1)).bound
    have ht : Tendsto (fun D : ℕ ↦ (((D : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_zero, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp inverse_dimension
    apply vanishing_coefficient (n := n) (C := B + C)
    filter_upwards [ht.eventually hc, hu, eventually_ge_atTop 1] with D hd hf hD
    let z : ℂ := ((D : ℝ)⁻¹ : ℝ)
    have he : ‖z‖ = (D : ℝ)⁻¹ := by simp [z]
    change ‖F (0 + z) - P.partialSum (n + 1) z‖ ≤ C * ‖‖z‖ ^ (n + 1)‖ at hd
    rw [zero_add, first_survivor P n (fun i hi ↦ ih i hi (hi.trans hn)), he, Real.norm_of_nonneg (by positivity)] at hd
    have hf' : ‖F z‖ ≤ B * (D : ℝ)⁻¹ ^ (n + 1) := hf.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hD)) hn) hb)
    have he' : (D : ℝ)⁻¹ ^ n * ‖P.coeff n‖ = ‖z ^ n * P.coeff n‖ := by rw [norm_mul, norm_pow, he]
    rw [add_mul, he']
    rw [norm_sub_rev] at hd
    exact (norm_le_norm_add_norm_sub' _ (F z)).trans (add_le_add hf' hd)

theorem log_bound_near_one {x : ℝ} (hx : |x - 1| ≤ 1 / 2) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hs : |1 - x| < 1 := by rw [abs_sub_comm]; linarith
  have hu := Real.abs_log_sub_add_sum_range_le hs 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_sub_cancel, pow_one,
    abs_sub_comm 1 x] at hu
  exact hu.trans (by
    apply (div_le_iff₀ (by linarith : 0 < 1 - |x - 1|)).mpr
    nlinarith [abs_nonneg (x - 1)])

open TNLean.PEPS (TorusVertex torusGraph)
open ReadoutBorn
open scoped ENNReal

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

def fixedMoment (Λ : Finset TV) (h j m D : ℕ) : ℝ :=
  ∫ x, fixedPartition Λ h j D x ^ m ∂gaussianGraphLaw TG D 1

theorem fixed_log_bound {Λ : Finset TV} {v : TV} (hv : v ∉ Λ)
    {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℕ in atTop,
      0 < fixedMoment Λ h j m D ∧ |Real.log (fixedMoment Λ h j m D)| ≤ B * (D : ℝ)⁻¹ ^ h := by
  obtain ⟨C, hc, hb⟩ := fixed_moments hv hh hj m
  have ht : Tendsto (fun D : ℕ ↦ C * (D : ℝ)⁻¹ ^ h) atTop (𝓝 0) := by
    simpa only [zero_pow hh.ne', mul_zero] using (inverse_dimension.pow h).const_mul C
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with D hd hD
  have : NeZero D := ⟨hd.ne'⟩
  have hu : |fixedMoment Λ h j m D - 1| ≤ C * (D : ℝ)⁻¹ ^ h := (hb D).2
  have hs := hu.trans hD.le
  refine ⟨by linarith [(abs_le.mp hs).1], (log_bound_near_one hs).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

/-- Any analytic continuation of the real log moments at the sampled
points has zero coefficients below order h. Analyticity is a hypothesis. -/
theorem fixed_log_taylor {Λ : Finset TV} {v : TV} (hv : v ∉ Λ)
    {h j : ℕ} (hh : 0 < h) (hj : h ≤ j) (m : ℕ)
    {F : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ} (ha : HasFPowerSeriesAt F P 0)
    (he : ∀ᶠ D : ℕ in atTop, F (D : ℂ)⁻¹ = (Real.log (fixedMoment Λ h j m D) : ℂ)) :
    ∀ n < h, P.coeff n = 0 := by
  obtain ⟨B, hb, hu⟩ := fixed_log_bound hv hh hj m
  refine coefficients_of_inverse_bound ha hb ?_
  filter_upwards [hu, he] with D hd heq
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, heq, Complex.norm_real, Real.norm_eq_abs]
  exact hd.2

end PEPSProofs.AmplitudeFinitePowers
