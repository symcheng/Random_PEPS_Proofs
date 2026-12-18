import QICLean.Analysis.TraceDistance
import QICLean.Analysis.TraceMulBound
import QICLean.Analysis.MatrixTraceInequalities
import QICLean.Analysis.EntropySubadditivity
import QICLean.Algebra.FiniteKroneckerOrder

/-! Trace-norm consequences of purity for the last prefix and two-hole cut in `amp:thm:finitepowers`. -/

noncomputable section

open scoped Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace PEPSProofs.AmplitudeFinitePowers

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def purity (σ : Matrix I I ℂ) : ℝ := (σ * σ).trace.re

theorem density_le_one {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ρ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hρ.nonneg).mp
  exact hρ.l2_opNorm_le_trace_re.trans (by simp [ht])

theorem purity_range {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    0 ≤ purity ρ ∧ purity ρ ≤ 1 := by
  refine ⟨hρ.re_trace_mul_nonneg hρ, ?_⟩
  exact (hρ.re_trace_mul_le_re_trace_mul (density_le_one hρ ht)).trans (by simp [ht])

theorem pure_test {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hr : ρ.trace = 1) (hs : σ.trace = 1)
    (hproj : ρ * ρ = ρ) :
    1 - (ρ * σ).trace.re ≤ Matrix.traceDistance ρ σ := by
  have h := Matrix.re_trace_mul_sub_le_traceDistance hρ.isHermitian hσ.isHermitian
    (hr.trans hs.symm) hρ.nonneg (density_le_one hρ hr)
  rwa [hproj, hr, Complex.one_re] at h

theorem prefix_distance {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hr : ρ.trace = 1) (hs : σ.trace = 1)
    (hproj : ρ * ρ = ρ) :
    2 * (1 - Real.sqrt (purity σ)) ≤ 2 * Matrix.traceDistance ρ σ ∧
      2 * Matrix.traceDistance ρ σ ≤ 2 := by
  have hu := hρ.norm_trace_mul_le σ
  rw [hr, Complex.one_re, one_mul] at hu
  have hsq := Matrix.l2_opNorm_sq_le_trace_conjTranspose_mul_self_re σ
  rw [hσ.isHermitian.eq] at hsq
  have hl : (ρ * σ).trace.re ≤ Real.sqrt (purity σ) :=
    (Complex.re_le_norm _).trans (hu.trans (Real.le_sqrt_of_sq_le hsq))
  constructor <;> linarith [pure_test hρ hσ hr hs hproj, Matrix.traceDistance_le_one hρ hσ hr hs]

/-- Product of the two actual marginals of the joint cut state. -/
def independentMarginals (ρ : Matrix (I × J) (I × J) ℂ) :=
  Matrix.partialTraceRight ρ ⊗ₖ Matrix.partialTraceLeft ρ

theorem two_hole_distance {ρ : Matrix (I × J) (I × J) ℂ}
    (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (hproj : ρ * ρ = ρ) :
    2 * (1 - purity (Matrix.partialTraceRight ρ)) ≤
        2 * Matrix.traceDistance ρ (independentMarginals ρ) ∧
      2 * Matrix.traceDistance ρ (independentMarginals ρ) ≤ 2 := by
  have hs : (independentMarginals ρ).PosSemidef :=
    hρ.partialTraceRight.kronecker hρ.partialTraceLeft
  have ht : (independentMarginals ρ).trace = 1 := by
    rw [independentMarginals, Matrix.trace_kronecker, Matrix.trace_partialTraceRight,
      Matrix.trace_partialTraceLeft, hr, one_mul]
  have hb := density_le_one hρ.partialTraceLeft ((Matrix.trace_partialTraceLeft ρ).trans hr)
  have hk := Matrix.kronecker_mono_of_posSemidef le_rfl hb hρ.partialTraceRight hρ.partialTraceLeft
  have hu : (ρ * independentMarginals ρ).trace.re ≤ purity (Matrix.partialTraceRight ρ) := by
    rw [purity, Matrix.trace_partialTraceRight_mul]
    exact hρ.re_trace_mul_le_re_trace_mul hk
  constructor <;> linarith [pure_test hρ hs hr ht hproj, Matrix.traceDistance_le_one hρ hs hr ht]

end PEPSProofs.AmplitudeFinitePowers
