import QICLean.Analysis.TraceNormFrobenius
import Mathlib.Probability.Moments.Variance

/-!
# From squared Hilbert–Schmidt error to mean trace error

The final norm comparison in the proof of `fd:thm:fivefull`. The full
projected-sector second-moment estimate is an input to this step.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius NNReal

namespace PEPSProofs

/-- The finite-dimensional trace norm is continuous in the Frobenius topology. -/
theorem continuous_traceNorm (d : ℕ) :
    Continuous (Matrix.traceNorm : Matrix (Fin d) (Fin d) ℂ → ℝ) := by
  let c : ℝ≥0 := ⟨Real.sqrt d, Real.sqrt_nonneg _⟩
  apply (LipschitzWith.of_dist_le_mul (K := c) ?_).continuous
  intro A B
  rw [Real.dist_eq, dist_eq_norm]
  change |Matrix.traceNorm A - Matrix.traceNorm B| ≤ Real.sqrt d * ‖A - B‖
  have hsub₁ := Matrix.traceNorm_add_le (A - B) B
  have hsub₂ := Matrix.traceNorm_add_le (B - A) A
  rw [sub_add_cancel] at hsub₁ hsub₂
  have hnorm₁ := Matrix.traceNorm_le_sqrt_dim_mul_frobenius_norm (A - B)
  have hnorm₂ := Matrix.traceNorm_le_sqrt_dim_mul_frobenius_norm (B - A)
  rw [norm_sub_rev] at hnorm₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem integral_norm_le_sqrt_second_moment {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → E) (hf : AEStronglyMeasurable f μ)
    (hsecond : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    Integrable (fun x ↦ ‖f x‖) μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hLp : MemLp (fun x ↦ ‖f x‖) 2 μ := (memLp_two_iff_integrable_sq hf.norm).2 hsecond
  have hvar := variance_nonneg (fun x ↦ ‖f x‖) μ
  rw [variance_eq_sub hLp] at hvar
  exact ⟨hLp.integrable (by norm_num), Real.le_sqrt_of_sq_le (sub_nonneg.mp hvar)⟩

/-- Cauchy--Schwarz on the probability space and the matrix dimension bound
convert the squared Hilbert--Schmidt error into a mean trace-norm bound. -/
theorem integral_traceNorm_le_sqrt_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (Δ : Ω → Matrix (Fin d) (Fin d) ℂ) (hΔ : AEStronglyMeasurable Δ μ)
    (hsecond : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ Matrix.traceNorm (Δ ω)) μ ∧
      (∫ ω, Matrix.traceNorm (Δ ω) ∂μ) ≤
        Real.sqrt d * Real.sqrt (∫ ω, ‖Δ ω‖ ^ 2 ∂μ) := by
  obtain ⟨hint, hmean⟩ := integral_norm_le_sqrt_second_moment μ Δ hΔ hsecond
  have hscaled : Integrable (fun ω ↦ Real.sqrt d * ‖Δ ω‖) μ :=
    hint.const_mul _
  have htrace : Integrable (fun ω ↦ Matrix.traceNorm (Δ ω)) μ := by
    refine hscaled.mono' ((continuous_traceNorm d).comp_aestronglyMeasurable hΔ) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (Matrix.traceNorm_nonneg _)]
    exact Matrix.traceNorm_le_sqrt_dim_mul_frobenius_norm _
  refine ⟨htrace, ?_⟩
  calc
    _ ≤ ∫ ω, Real.sqrt d * ‖Δ ω‖ ∂μ :=
      integral_mono htrace hscaled fun ω ↦ Matrix.traceNorm_le_sqrt_dim_mul_frobenius_norm (Δ ω)
    _ = Real.sqrt d * (∫ ω, ‖Δ ω‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean (Real.sqrt_nonneg _)

/-- Four bond-five legs have total dimension `5^4 = 625`. The source's
prefactor 50 follows from the squared prefactor 4. -/
theorem mean_trace_frontier_five {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Δ : Ω → Matrix (Fin 625) (Fin 625) ℂ) (hΔ : AEStronglyMeasurable Δ μ)
    (hsecond : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μ) (t : ℕ)
    (hbound : (∫ ω, ‖Δ ω‖ ^ 2 ∂μ) ≤ 4 * (49 / 50 : ℝ) ^ t) :
    (∫ ω, Matrix.traceNorm (Δ ω) ∂μ) ≤ 50 * Real.sqrt ((49 / 50 : ℝ) ^ t) := by
  have hdim : Real.sqrt (625 : ℝ) = 25 := by
    rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hi : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    _ ≤ Real.sqrt (625 : ℝ) * Real.sqrt (∫ ω, ‖Δ ω‖ ^ 2 ∂μ) :=
      (integral_traceNorm_le_sqrt_second_moment μ Δ hΔ hsecond).2
    _ ≤ Real.sqrt (625 : ℝ) * Real.sqrt (4 * (49 / 50 : ℝ) ^ t) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [hdim, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hi, ← mul_assoc]
      norm_num

end PEPSProofs
