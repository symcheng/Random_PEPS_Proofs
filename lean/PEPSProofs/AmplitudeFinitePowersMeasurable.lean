import PEPSProofs.AmplitudeFinitePowersCut
import PEPSProofs.AmplitudeFinitePowersMean
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Measurability of both trace errors for general finite boundary indices. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open scoped Matrix Kronecker ComplexOrder

variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [MeasurableSpace Ω]

/-- Twice QICLean's trace distance equals the trace norm in a numbered basis. -/
theorem twice_distance {ρ σ : Matrix I I ℂ} (hr : ρ.IsHermitian) (hs : σ.IsHermitian)
    {d : ℕ} (e : Fin d ≃ I) :
    2 * Matrix.traceDistance ρ σ =
      Matrix.traceNorm (ρ.submatrix e e - σ.submatrix e e) := by
  rw [← Matrix.traceDistance_submatrix_equiv e hr hs, Matrix.traceDistance_eq_traceNorm]
  ring

theorem measurable_twice_distance {ρ σ : Ω → Matrix I I ℂ}
    (hr : Measurable ρ) (hs : Measurable σ)
    (hr' : ∀ x, (ρ x).IsHermitian) (hs' : ∀ x, (σ x).IsHermitian) :
    Measurable (fun x ↦ 2 * Matrix.traceDistance (ρ x) (σ x)) := by
  let e := (Fintype.equivFin I).symm
  simp_rw [fun x ↦ twice_distance (hr' x) (hs' x) e]
  apply (continuous_traceNorm _).measurable.comp
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact ((measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp hr)).sub
    ((measurable_pi_apply (e j)).comp ((measurable_pi_apply (e i)).comp hs))

omit [DecidableEq I] [DecidableEq J] in
theorem measurable_product {ρ : Ω → Matrix (I × J) (I × J) ℂ} (hr : Measurable ρ) :
    Measurable (fun x ↦ independentMarginals (ρ x)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [independentMarginals, Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply,
    Matrix.partialTraceLeft_apply]
  refine Measurable.mul (Finset.measurable_fun_sum _ fun k _ ↦ ?_)
    (Finset.measurable_fun_sum _ fun k _ ↦ ?_)
  · exact (measurable_pi_apply (j.1, k)).comp ((measurable_pi_apply (i.1, k)).comp hr)
  · exact (measurable_pi_apply (k, j.2)).comp ((measurable_pi_apply (k, i.2)).comp hr)

variable {μ : Measure Ω}

theorem prefix_estimate {ρ σ : Ω → Matrix I I ℂ}
    (hr : Measurable ρ) (hs : Measurable σ)
    (hr' : ∀ x, (ρ x).PosSemidef) (hs' : ∀ x, (σ x).PosSemidef)
    (ht : ∀ᵐ x ∂μ, (ρ x).trace = 1 ∧ (σ x).trace = 1 ∧ ρ x * ρ x = ρ x) :
    TraceEstimate μ (fun x ↦ purity (σ x)) (fun x ↦ 2 * Matrix.traceDistance (ρ x) (σ x)) := by
  have h := ht.mono fun x hx ↦ prefix_distance (hr' x) (hs' x) hx.1 hx.2.1 hx.2.2
  refine ⟨(measurable_twice_distance hr hs (fun x ↦ (hr' x).isHermitian)
    (fun x ↦ (hs' x).isHermitian)).aestronglyMeasurable, ?_, h.mono fun _ hx ↦ hx.1⟩
  exact h.mono fun x hx ↦ ⟨mul_nonneg (by norm_num) (Matrix.traceDistance_nonneg _ _), hx.2⟩

theorem split_estimate {ρ : Ω → Matrix (I × J) (I × J) ℂ}
    (hr : Measurable ρ) (hr' : ∀ x, (ρ x).PosSemidef)
    (ht : ∀ᵐ x ∂μ, (ρ x).trace = 1 ∧ ρ x * ρ x = ρ x) :
    TraceEstimate μ (fun x ↦ purity (Matrix.partialTraceRight (ρ x)))
      (fun x ↦ 2 * Matrix.traceDistance (ρ x) (independentMarginals (ρ x))) := by
  have h := ht.mono fun x hx ↦ two_hole_distance (hr' x) hx.1 hx.2
  refine ⟨(measurable_twice_distance hr (measurable_product hr) (fun x ↦ (hr' x).isHermitian)
    (fun x ↦ ((hr' x).partialTraceRight.kronecker (hr' x).partialTraceLeft).isHermitian)
    ).aestronglyMeasurable, ?_, ?_⟩
  · exact h.mono fun x hx ↦ ⟨mul_nonneg (by norm_num) (Matrix.traceDistance_nonneg _ _), hx.2⟩
  filter_upwards [ht, h] with x hx hx'
  have hp := purity_range (hr' x).partialTraceRight
    ((Matrix.trace_partialTraceRight (ρ x)).trans hx.1)
  have hle := Real.le_sqrt_of_sq_le ((pow_two _).le.trans (mul_le_of_le_one_right hp.1 hp.2))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) (by norm_num : (0 : ℝ) ≤ 2)).trans hx'.1

end PEPSProofs.AmplitudeFinitePowers
