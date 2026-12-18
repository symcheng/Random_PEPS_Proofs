import PEPSProofs.FrontierHaarBoundary
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Uniform integrability of finite-dimensional coordinate functionals of the
normalized cut states. -/

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal

namespace PEPSProofs

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integrable_continuous_density_sub (F : Matrix ι ι ℂ → ℝ) (hF : Continuous F)
    (ρ σ : Ω → Matrix ι ι ℂ) (hmeas : Measurable (fun x ↦ σ x - ρ x))
    (hρ : ∀ᵐ x ∂μ, (ρ x).PosSemidef ∧ (ρ x).trace = 1)
    (hσ : ∀ᵐ x ∂μ, (σ x).PosSemidef ∧ (σ x).trace = 1) :
    Integrable (fun x ↦ F (σ x - ρ x)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Matrix ι ι ℂ) 2).exists_bound_of_continuousOn
    hF.continuousOn
  refine (integrable_const C).mono' (hF.measurable.comp hmeas).aestronglyMeasurable ?_
  filter_upwards [hρ, hσ] with x hxρ hxσ
  have hρ' := FrontierHaar.frobenius_sq_le_one_of_density _ hxρ.1 hxρ.2
  have hσ' := FrontierHaar.frobenius_sq_le_one_of_density _ hxσ.1 hxσ.2
  have hρ₀ : ‖ρ x‖ ≤ 1 := by nlinarith [norm_nonneg (ρ x)]
  have hσ₀ : ‖σ x‖ ≤ 1 := by nlinarith [norm_nonneg (σ x)]
  apply hC
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_sub_le _ _).trans (by linarith)

omit [IsFiniteMeasure μ] in
/-- Minkowski combines the matrix and scalar error terms after squaring and
averaging. This applies to the vector of selected coordinate readouts. -/
theorem integral_sq_norm_add_le {E : Type*} [NormedAddCommGroup E] {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x + g x‖ ^ 2 ∂μ) ≤
      (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) ^ 2 := by
  have hLP (h : Ω → E) (hh : AEStronglyMeasurable h μ) :
      lpNorm h 2 μ = Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hh, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  have h := lpNorm_add_le (g := g) hf (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [hLP (f + g) (hf.add hg).aestronglyMeasurable, hLP f hf.aestronglyMeasurable,
    hLP g hg.aestronglyMeasurable] at h
  have h₀ := Real.sqrt_nonneg (∫ x, ‖f x + g x‖ ^ 2 ∂μ)
  have hs := pow_le_pow_left₀ h₀ h 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))] at hs
  exact hs

omit [IsFiniteMeasure μ] in
/-- Combine the coordinates of the matrix and normalization terms after
evaluating the same local channel on both inputs. -/
theorem integral_sq_norm_from_two_terms {E : Type*} [NormedAddCommGroup E]
    {F A B : Ω → E} {a b : ℝ} (hF : ∀ᵐ x ∂μ, F x = A x - B x)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (ha : (∫ x, ‖A x‖ ^ 2 ∂μ) ≤ a) (hb : (∫ x, ‖B x‖ ^ 2 ∂μ) ≤ b) :
    (∫ x, ‖F x‖ ^ 2 ∂μ) ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
  have h := integral_sq_norm_add_le hA hB.neg
  simp only [Pi.neg_apply, norm_neg, ← sub_eq_add_neg] at h
  have hEq : (fun x ↦ ‖F x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖A x - B x‖ ^ 2 :=
    hF.mono (fun _ hx ↦ congrArg (fun y : E ↦ ‖y‖ ^ 2) hx)
  rw [integral_congr_ae hEq]
  refine h.trans (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ 2)
  exact add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)

end PEPSProofs
