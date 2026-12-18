import PEPSProofs.LowCornerEndpoint
import PEPSProofs.LowCornerChord

/-! The two conditional square bounds and the signed term use one common
inverse moment. Cauchy–Schwarz is applied only after averaging the exterior. -/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace PEPSProofs.LowCorner

def charge (k f h V U : ℝ) :=
  f * (1 - 1 / k ^ 2) * V + f * (1 + 2 / k) / k * h * U +
    7 * (f * (1 - 1 / k ^ 2)) / (3 * k) * Real.sqrt (V * h * U)

variable {k f h V U : ℝ}

theorem row_nonneg (hk : 1 ≤ k) : 0 ≤ 1 - 1 / k ^ 2 := by
  rw [one_div]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hk))

theorem charge_mono (hk : 1 ≤ k) (hf : 0 ≤ f) (hh : 0 ≤ h)
    (hv : 0 ≤ V) (hu : 0 ≤ U) {V' U' : ℝ} (hV : V ≤ V') (hU : U ≤ U') :
    charge k f h V U ≤ charge k f h V' U' := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have ha := row_nonneg hk
  unfold charge
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hV (by positivity))
    (mul_le_mul_of_nonneg_left hU (by positivity)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul (mul_le_mul_of_nonneg_right hV hh) hU hu (mul_nonneg (hv.trans hV) hh)))
      (by positivity))

theorem charge_scale {m : ℝ} (hm : 0 ≤ m) :
    charge k f h (m * V) (m * U) = m * charge k f h V U := by
  have e : m * V * h * (m * U) = m ^ 2 * (V * h * U) := by ring
  unfold charge
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

theorem memLp_sqrt (hx : ∀ x, 0 ≤ X x) (hi : Integrable X μ) :
    MemLp (fun x ↦ Real.sqrt (X x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.measurable.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, Real.sq_sqrt (hx _)] using hi

theorem sqrt_product (hx : ∀ x, 0 ≤ X x) (hy : ∀ x, 0 ≤ Y x)
    (hi : Integrable X μ) (hj : Integrable Y μ) :
    Integrable (fun x ↦ Real.sqrt (X x * Y x)) μ ∧
    (∫ x, Real.sqrt (X x * Y x) ∂μ) ≤ Real.sqrt ((∫ x, X x ∂μ) * ∫ x, Y x ∂μ) := by
  have h₁ := memLp_sqrt hx hi
  have h₂ := memLp_sqrt hy hj
  simp_rw [Real.sqrt_mul (hx _), Real.sqrt_mul (integral_nonneg hx)]
  refine ⟨h₁.integrable_mul h₂, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun x ↦ Real.sqrt (X x)) (g := fun x ↦ Real.sqrt (Y x))
    Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using h₁)
    (by simpa only [ENNReal.ofReal_ofNat] using h₂)
  simpa only [Pi.mul_apply, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (hx _), Real.sq_sqrt (hy _)] using h

theorem charge_integral (hk : 1 ≤ k) (hf : 0 ≤ f) (hh : 0 ≤ h)
    (hx : ∀ x, 0 ≤ X x) (hy : ∀ x, 0 ≤ Y x)
    (hi : Integrable X μ) (hj : Integrable Y μ)
    (hv : (∫ x, X x ∂μ) ≤ V) (hu : (∫ x, Y x ∂μ) ≤ U) :
    Integrable (fun x ↦ charge k f h (X x) (Y x)) μ ∧
    (∫ x, charge k f h (X x) (Y x) ∂μ) ≤ charge k f h V U := by
  obtain ⟨hsi, hsb⟩ := sqrt_product (X := fun x ↦ X x * h)
    (fun x ↦ mul_nonneg (hx x) hh) hy (hi.mul_const h) hj
  rw [integral_mul_const] at hsb
  have hk₀ := zero_le_one.trans hk
  have ha := row_nonneg hk
  have h₁ := hi.const_mul (f * (1 - 1 / k ^ 2))
  have h₂ := hj.const_mul (f * (1 + 2 / k) / k * h)
  have h₃ := hsi.const_mul (7 * (f * (1 - 1 / k ^ 2)) / (3 * k))
  refine ⟨(h₁.add h₂).add h₃, le_trans ?_
    (charge_mono hk hf hh (integral_nonneg hx) (integral_nonneg hy) hv hu)⟩
  unfold charge
  have h₁₂ : Integrable (fun x ↦ f * (1 - 1 / k ^ 2) * X x +
      f * (1 + 2 / k) / k * h * Y x) μ := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsb (by positivity))

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [SFinite ν] [SFinite μ]

theorem prod_upper {F : Ω × Ξ → ℝ} (hm : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (hi : Integrable X μ)
    (hF : ∀ᵐ x ∂μ, Integrable (fun y ↦ F (x, y)) ν ∧ (∫ y, F (x, y) ∂ν) ≤ X x) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) ≤ ∫ x, X x ∂μ := by
  have hp : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hF.mono fun _ h ↦ h.1, hi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [hF] with x hx
    have hnn : 0 ≤ ∫ y, F (x, y) ∂ν := integral_nonneg fun y ↦ hn _
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), abs_of_nonneg hnn]
    exact hx.2
  refine ⟨hp, ?_⟩
  rw [integral_prod F hp]
  exact integral_mono_ae hp.integral_prod_left hi (hF.mono fun _ h ↦ h.2)

theorem prod_upper_swap {F : Ξ × Ω → ℝ} (hm : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (hi : Integrable X μ)
    (hF : ∀ᵐ x ∂μ, Integrable (fun y ↦ F (y, x)) ν ∧ (∫ y, F (y, x) ∂ν) ≤ X x) :
    Integrable F (ν.prod μ) ∧ (∫ p, F p ∂ν.prod μ) ≤ ∫ x, X x ∂μ := by
  have hp := prod_upper (hm.comp measurable_swap) (fun q ↦ hn q.swap) hi hF
  refine ⟨integrable_swap_iff.mp hp.1, ?_⟩
  rw [← integral_prod_swap]
  exact hp.2

end PEPSProofs.LowCorner
