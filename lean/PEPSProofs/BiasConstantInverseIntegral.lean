import PEPSProofs.BiasConstantGammaTerm

/-! Laplace integral for the q = 3/2 inverse moment in
`bias:eq:scalarmeaninverse`, without an integrability assumption on the inverse. -/

open MeasureTheory Set
open scoped ENNReal

namespace PEPSProofs.BiasConstant

private theorem inverse_laplace {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal ((1 / z) ^ (3 / 2 : ℝ)) = ∫⁻ t : ℝ in Ioi 0,
      ENNReal.ofReal (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) * Real.exp (-(t * z))) := by
  have h := weighted_gamma (a := 3 / 2) (c := (Real.Gamma (3 / 2))⁻¹)
    (by norm_num) hz (by positivity)
  rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one] at h
  refine h.symm.trans (lintegral_congr fun t ↦ ?_)
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, mul_comm z]
  congr 1
  ring

/-- Tonelli transfers the inverse moment of a positive random variable
to the integral of its Laplace transform. -/
theorem inverse_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : Ω → ℝ) (hz : Measurable Z) (hp : ∀ᵐ z ∂ν, 0 < Z z) :
    (∫⁻ z, ENNReal.ofReal ((1 / Z z) ^ (3 / 2 : ℝ)) ∂ν) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
        (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) * (∫ z, Real.exp (-(t * Z z)) ∂ν)) := by
  let K (z : Ω) (t : ℝ) := ENNReal.ofReal
    (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) * Real.exp (-(t * Z z)))
  calc
    _ = ∫⁻ z, (∫⁻ t : ℝ in Ioi 0, K z t) ∂ν := by
      exact lintegral_congr_ae (hp.mono fun _ h ↦ inverse_laplace h)
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ z, K z t ∂ν := by
      apply lintegral_lintegral_swap
      change AEMeasurable (fun p : Ω × ℝ ↦ K p.1 p.2) _
      unfold K
      fun_prop
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hi : Integrable (fun z ↦ Real.exp (-(t * Z z))) ν := by
        refine Integrable.of_bound (by fun_prop) 1 ?_
        filter_upwards [hp] with z h
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos ht' h).le)
      unfold K
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) ?_, integral_const_mul]
      exact ae_of_all _ fun z ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)

end PEPSProofs.BiasConstant
