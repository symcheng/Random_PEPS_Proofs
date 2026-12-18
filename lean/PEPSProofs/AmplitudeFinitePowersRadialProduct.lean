import PEPSProofs.AmplitudeFinitePowersAngular
import PEPSProofs.AmplitudeFinitePowersPeel

/-! Separate a radial observable from a sample-dependent family of degree-zero observables. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open ProbabilityTheory QICLean.ComplexGaussian ReadoutBorn
open scoped ENNReal Matrix ComplexOrder

theorem indep_snd_family {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {μ : Measure Ω} {ν : Measure I} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : I → ℝ} {F : Ω × I → ℝ} (hg : Measurable g) (hF : Measurable F)
    (h : ∀ ω, IndepFun g (fun x ↦ F (ω, x)) ν) :
    IndepFun (fun z ↦ g z.2) F (μ.prod ν) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  have hx : MeasurableSet ((fun z : Ω × I ↦ g z.2) ⁻¹' s) := (hg.comp measurable_snd) hs
  have hy := hF ht
  rw [Measure.prod_apply (hx.inter hy), Measure.prod_apply hx, Measure.prod_apply hy]
  have he (ω : Ω) :
      ν (Prod.mk ω ⁻¹' ((fun z : Ω × I ↦ g z.2) ⁻¹' s ∩ F ⁻¹' t)) =
        ν (g ⁻¹' s) * ν (Prod.mk ω ⁻¹' (F ⁻¹' t)) :=
    indepFun_iff_measure_inter_preimage_eq_mul.mp (h ω) s t hs ht
  simp only [he, show ∀ ω : Ω, Prod.mk ω ⁻¹' ((fun z : Ω × I ↦ g z.2) ⁻¹' s) = g ⁻¹' s
    from fun _ ↦ rfl, lintegral_const, measure_univ, mul_one]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hy)]

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def rowScale (x : Row I) := ‖x‖ ^ 2 / 2 / Fintype.card I

theorem rowScale_trace (x : Row I) :
    (rowScale x : ℂ) = (gaussianProbeMatrix x).trace / Fintype.card I := by
  rw [row_trace_radius, rowScale, Complex.ofReal_div, Complex.ofReal_natCast]

theorem rowScale_mean :
    (∫ x : Row I, rowScale x ∂law (Fin 1 × I)) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_one]
  simp_rw [rowScale_trace]
  rw [integral_div, trace_mean, div_self (by exact_mod_cast Fintype.card_ne_zero)]

theorem rowScale_square :
    (∫ x : Row I, rowScale x ^ 2 ∂law (Fin 1 × I)) = 1 + (Fintype.card I : ℝ)⁻¹ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, rowScale_trace, div_pow]
  rw [integral_div, raw_trace_sq]
  push_cast
  have h : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem radial_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω × Row I → ℝ} (hm : Measurable F)
    (hs : ∀ ω (a : ℝ), 0 < a → ∀ x, F (ω, a • x) = F (ω, x)) (k : ℕ) :
    let ν := law (Fin 1 × I)
    (∫ z, rowScale z.2 ^ k * F z ∂μ.prod ν) =
      (∫ x, rowScale x ^ k ∂ν) * ∫ z, F z ∂μ.prod ν := by
  intro ν
  have hg : Measurable (fun x : Row I ↦ rowScale x ^ k) := by unfold rowScale; fun_prop
  have hi (ω : Ω) :
      IndepFun (fun x ↦ rowScale x ^ k) (fun x ↦ F (ω, x)) ν := by
    have hf := hm.comp (measurable_const (a := ω) |>.prodMk measurable_id)
    exact (radius_independent hf (hs ω)).comp
      (φ := fun t : ℝ ↦ (t ^ 2 / 2 / Fintype.card I) ^ k) (ψ := id) (by fun_prop) measurable_id
  have h := indep_snd_family (μ := μ) hg hm hi
  rw [h.integral_fun_mul_eq_mul_integral (hg.comp measurable_snd).aestronglyMeasurable
    hm.aestronglyMeasurable, integral_fun_snd (fun x ↦ rowScale x ^ k), probReal_univ, one_smul]

end PEPSProofs.AmplitudeFinitePowers
