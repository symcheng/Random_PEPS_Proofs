import QICLean.Analysis.TraceNormAbs
import QICLean.Algebra.MatrixAux
import Mathlib.Tactic.Linarith

/-! The deterministic trace comparison in the Gaussian log-probe. -/

open scoped Matrix MatrixOrder ComplexOrder

namespace PEPSProofs

/-- The scalar absolute value of the trace readout is dominated by the
positive readout with the matrix absolute value. This is the deterministic
step in `lem:probe` and is valid even when the matrices are singular. -/
theorem abs_re_trace_mul_le_trace_abs_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H M : Matrix ι ι ℂ} (hH : H.IsHermitian) (hM : M.PosSemidef) :
    |(H * M).trace.re| ≤ ((CFC.abs H) * M).trace.re := by
  have hself := hH.isSelfAdjoint
  have hminus : (CFC.abs H - H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (by
    rw [CFC.abs_sub_self H hself]
    exact nsmul_nonneg (CFC.negPart_nonneg H) 2)
  have hplus : (CFC.abs H + H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (by
    rw [CFC.abs_add_self H hself]
    exact nsmul_nonneg (CFC.posPart_nonneg H) 2)
  have hupper := (Complex.nonneg_iff.mp (hminus.trace_mul_nonneg hM)).1
  have hlower := (Complex.nonneg_iff.mp (hplus.trace_mul_nonneg hM)).1
  rw [sub_mul, Matrix.trace_sub, Complex.sub_re] at hupper
  rw [add_mul, Matrix.trace_add, Complex.add_re] at hlower
  exact abs_le.mpr ⟨by linarith, sub_nonneg.mp hupper⟩

/-- Reading out a function of a Hermitian matrix amounts to reading the
diagonal of the probe in that matrix's eigenbasis. -/
theorem re_trace_cfc_mul_eq_eigenbasis_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (M : Matrix ι ι ℂ) :
    ((hH.cfc f) * M).trace.re =
      ∑ i, f (hH.eigenvalues i) *
        ((star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * M *
          (hH.eigenvectorUnitary : Matrix ι ι ℂ)) i i).re := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let diag := Matrix.diagonal (fun i ↦ (f (hH.eigenvalues i) : ℂ))
  have hdiag : hH.cfc f = U * diag * star U := hH.cfc_form f
  have hcycle : ((U * diag * star U) * M).trace = (diag * (star U * M * U)).trace := by
    calc
      _ = (U * (diag * (star U * M))).trace := by simp only [mul_assoc]
      _ = ((diag * (star U * M)) * U).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  rw [hdiag, hcycle]
  simp [diag, Matrix.trace, Matrix.diagonal_mul, Complex.mul_re, U]

/-- The eigenbasis weights in the positive readout are the absolute
eigenvalues of the Hermitian input. -/
theorem re_trace_abs_mul_eq_eigenbasis_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (M : Matrix ι ι ℂ) :
    ((CFC.abs H) * M).trace.re =
      ∑ i, |hH.eigenvalues i| *
        ((star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * M *
          (hH.eigenvectorUnitary : Matrix ι ι ℂ)) i i).re := by
  rw [CFC.abs_eq_cfc_norm H hH.isSelfAdjoint, hH.cfc_eq]
  simpa only [Real.norm_eq_abs] using re_trace_cfc_mul_eq_eigenbasis_sum hH (‖·‖) M

theorem traceNorm_eq_sum_abs_eigenvalues {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    Matrix.traceNorm H = ∑ i, |hH.eigenvalues i| := by
  rw [Matrix.traceNorm_eq_re_trace_abs, CFC.abs_eq_cfc_norm H hH.isSelfAdjoint,
    hH.cfc_eq, ← RCLike.re_eq_complex_re]
  simpa only [Real.norm_eq_abs] using hH.trace_cfc_eq_sum_re (‖·‖)

end PEPSProofs
