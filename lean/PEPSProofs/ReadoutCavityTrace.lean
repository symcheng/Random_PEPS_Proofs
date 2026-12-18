import PEPSProofs.ReadoutClosedRows

/-! The normalized trace pairing for the closed cavity register is exactly
the row-grouped Gaussian probe on the original sample. -/

open QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Kronecker Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {d p : ℕ}

private def closedRankOne (s : Fin p) (x : Sample (Fin p × (Fin d × I))) :
    Matrix (Fin d × I) (Fin d × I) ℂ :=
  Matrix.of fun i j ↦ coordinate (s, i) x * conj (coordinate (s, j) x)

def weightedClosedGram (w : Fin p → ℝ) (x : Sample (Fin p × (Fin d × I))) :
    Matrix (Fin d × I) (Fin d × I) ℂ := ∑ s : Fin p, (w s : ℂ) • closedRankOne s x

def closedDensity (τ : Matrix I I ℂ) (d : ℕ) : Matrix (Fin d × I) (Fin d × I) ℂ :=
  (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ τ

private theorem closedDensity_rankOne_trace (τ : Matrix I I ℂ) (s : Fin p)
    (x : Sample (Fin p × (Fin d × I))) :
    (closedDensity τ d * closedRankOne s x).trace = (τ * gaussianProbeMatrix (closedRowBlock s x)).trace := by
  let f (k : Fin d) (i j : I) := τ i j * (coordinate (s, (k, j)) x * conj (coordinate (s, (k, i)) x))
  have h_term (k : Fin d) (i : I) :
      (closedDensity τ d * closedRankOne s x) (k, i) (k, i) = (d : ℂ)⁻¹ * ∑ j, f k i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [closedDensity, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        ite_true, mul_one, closedRankOne, Matrix.of_apply, f, mul_assoc]
    · intro l _ hl
      simp [closedDensity, Ne.symm hl]
    · simp
  have h_probe (i : I) :
      (τ * gaussianProbeMatrix (closedRowBlock s x)) i i = (d : ℂ)⁻¹ * ∑ j, ∑ k, f k i j := by
    simp only [Matrix.mul_apply, gaussianProbeMatrix_apply, gaussianSiteEntry, coordinate_closedRowBlock,
      Finset.mul_sum, f]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, h_term, h_probe, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Trace the product cavity against the original weighted Gram to recover
the grouped probe. The weights and every Gaussian coordinate agree pointwise. -/
theorem closedWeightedProbe_eq_trace (τ : Matrix I I ℂ) (w : Fin p → ℝ)
    (x : Sample (Fin p × (Fin d × I))) :
    (closedDensity τ d * weightedClosedGram w x).trace.re = closedWeightedProbe τ w x := by
  simp only [weightedClosedGram, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, closedDensity_rankOne_trace, Complex.re_sum,
    Complex.re_ofReal_mul, closedWeightedProbe, gaussianProbeTrace]

end PEPSProofs.ReadoutBorn
