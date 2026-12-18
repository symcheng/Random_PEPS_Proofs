import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Each Poisson term of the inverse moment at q = 3/2 in
`bias:eq:scalarmeaninverse`. Tonelli's theorem lets us evaluate the two
Gamma integrals without assuming convergence of the Poisson series. -/

open MeasureTheory Set
open scoped ENNReal

namespace PEPSProofs.BiasConstant

/-- Euler's Gamma integral with a positive rate and a nonnegative weight. -/
theorem weighted_gamma {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (c * (t ^ (a - 1) * Real.exp (-(r * t))))) =
      ENNReal.ofReal (c * ((1 / r) ^ a * Real.Gamma a)) := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (by linarith) zero_lt_one hr
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c) ?_, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg hc (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _))

private theorem gamma_kernel {x s a : ℝ} (hx : 0 < x) (hs : 0 < s) (ha : 0 < a) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
      (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) / Real.Gamma a *
        (s ^ (a - 1) * Real.exp (-((1 + t / x) * s))))) =
      ENNReal.ofReal (x ^ (3 / 2 : ℝ) / Real.Gamma a *
        (s ^ (a - 3 / 2 - 1) * Real.exp (-(1 * s)))) := by
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
        (s ^ (a - 1) * Real.exp (-s) / Real.Gamma a / Real.Gamma (3 / 2) *
          (t ^ (3 / 2 - 1 : ℝ) * Real.exp (-(s / x * t)))) := by
      apply lintegral_congr
      intro t
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
        show -((1 + t / x) * s) = -s + -(s / x * t) by ring, Real.exp_add]
      congr 1
      ring
    _ = _ := by
      rw [weighted_gamma (by norm_num) (div_pos hs hx) (by positivity)]
      congr 1
      rw [one_mul, one_div, inv_div, Real.div_rpow hx.le hs.le,
        show a - 3 / 2 - 1 = a - 1 - 3 / 2 by ring, Real.rpow_sub hs (a - 1) (3 / 2)]
      field_simp

/-- The inverse moment of the shape-`n + 2` Gamma contribution with scale `1/x`,
before multiplying by its Poisson weight. -/
theorem gamma_term {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
      (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) * (1 + t / x)⁻¹ ^ (n + 2))) =
      ENNReal.ofReal (x ^ (3 / 2 : ℝ) * Real.Gamma ((n : ℝ) + 1 / 2) /
        Real.Gamma ((n : ℝ) + 2)) := by
  let a : ℝ := (n : ℝ) + 2
  have ha : 0 < a := by unfold a; positivity
  let K (t s : ℝ) := ENNReal.ofReal
    (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) / Real.Gamma a *
      (s ^ (a - 1) * Real.exp (-((1 + t / x) * s))))
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, K t s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hp : (1 / (1 + t / x)) ^ a = (1 + t / x)⁻¹ ^ (n + 2) := by
        rw [one_div, show a = ((n + 2 : ℕ) : ℝ) by simp [a], Real.rpow_natCast]
      unfold K
      rw [weighted_gamma ha (by positivity) (by positivity), hp]
      congr 1
      field_simp
    _ = ∫⁻ s : ℝ in Ioi 0, ∫⁻ t : ℝ in Ioi 0, K t s := by
      apply lintegral_lintegral_swap
      change AEMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2) _
      unfold K
      fun_prop
    _ = ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (x ^ (3 / 2 : ℝ) / Real.Gamma a *
        (s ^ (a - 3 / 2 - 1) * Real.exp (-(1 * s)))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact gamma_kernel hx (mem_Ioi.mp hs) ha
    _ = _ := by
      have hshift : a - 3 / 2 = (n : ℝ) + 1 / 2 := by unfold a; ring
      rw [weighted_gamma (by rw [hshift]; positivity) zero_lt_one (by positivity),
        div_one, Real.one_rpow, one_mul, hshift, div_mul_eq_mul_div]

end PEPSProofs.BiasConstant
