import PEPSProofs.BiasConstantGammaTerm
import PEPSProofs.BiasConstantSeries

/-! Expand the Laplace kernel as a nonnegative Poisson mixture, then
apply the finite polynomial bound before taking a supremum.
This proves the estimate without differentiating an infinite sum. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PEPSProofs.BiasConstant

private theorem coeff_gamma (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 2) =
      Real.sqrt Real.pi * coeff n * n.factorial := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, zero_add, Real.Gamma_one_half_eq]
    simp [coeff]
  | succ n ih =>
    rw [Nat.cast_succ, add_right_comm _ 1, add_right_comm _ 1 2,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      mul_div_mul_comm, ih, coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp

private def poissonTerm (x : ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-x) * x ^ n / n.factorial) * ENNReal.ofReal
    (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) * (1 + t / x)⁻¹ ^ (n + 2))

private theorem poisson_integral {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∫⁻ t : ℝ in Ioi 0, poissonTerm x n t) =
      ENNReal.ofReal (Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) * Real.exp (-x) *
        (coeff n * x ^ n)) := by
  unfold poissonTerm
  rw [lintegral_const_mul _ (by fun_prop), gamma_term hx,
    ← ENNReal.ofReal_mul (by positivity), mul_div_assoc (x ^ (3 / 2 : ℝ)), coeff_gamma]
  congr 1
  have hf : 0 < (n.factorial : ℝ) := by positivity
  field_simp

private theorem poisson_series {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ENNReal.ofReal (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) *
      ((1 + t / x)⁻¹ ^ 2 * Real.exp (-(t / (1 + t / x))))) =
        ∑' n, poissonTerm x n t := by
  let d := (1 + t / x)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have he : -(t / (1 + t / x)) = -x + x * d := by
    unfold d
    field_simp
    ring
  have hg : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hs : Summable (fun n : ℕ ↦ (x * d) ^ n / n.factorial) :=
    Real.summable_pow_div_factorial _
  rw [he, Real.exp_add, congrFun Real.exp_eq_exp_ℝ (x * d), NormedSpace.exp_eq_tsum_div,
    ← mul_assoc (_ ^ (2 : ℕ)), ← mul_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  unfold poissonTerm
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold d
  rw [mul_pow, pow_add]
  ring

theorem mixture_bound {x : ℝ} (hx : 0 < x)
    (hmax : ∀ N : ℕ, Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) * Real.exp (-x) *
      (∑ n ∈ Finset.range N, coeff n * x ^ n) ≤ 1.368) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) *
      ((1 + t / x)⁻¹ ^ 2 * Real.exp (-(t / (1 + t / x)))))) ≤ ENNReal.ofReal 1.368 := by
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ∑' n, poissonTerm x n t := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact poisson_series hx (mem_Ioi.mp ht)
    _ ≤ _ := by
      rw [lintegral_tsum (fun n ↦ by unfold poissonTerm; fun_prop), ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ ?_
      simp_rw [poisson_integral hx]
      rw [← ENNReal.ofReal_sum_of_nonneg (by
        intro n _
        have := coeff_nonneg n
        positivity), ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (hmax N)

end PEPSProofs.BiasConstant
