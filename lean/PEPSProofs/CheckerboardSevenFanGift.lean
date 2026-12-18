import PEPSProofs.CheckerboardSevenFanWide

/-! The black partner can absorb a joint purification of any number of arrivals. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate SevenGiftCertificate.Retained

variable {a b m n : ℕ} {R I : Type*} [Fintype R] [Fintype I]

/-- The conjugation is on the fresh black draw, never on the pending input. -/
def absorb (M : Matrix I R ℂ) (x : Sample (Fin a × (Fin 7 × I))) :
    Matrix (Fin 7) (Fin a × R) ℂ :=
  fun d t ↦ ∑ l, star (coordinate (t.1,(d,l)) x) * M l t.2

omit [Fintype R] in
theorem measurable_absorb {X : Type*} [MeasurableSpace X] {M : X → Matrix I R ℂ}
    (hm : Measurable M) {x : X → Sample (Fin a × (Fin 7 × I))} (hx : Measurable x) :
    Measurable (fun t ↦ absorb (M t) (x t)) := by
  refine Measurable.of_eval fun d ↦ Measurable.of_eval fun i ↦
    Finset.measurable_fun_sum _ fun l _ ↦ ?_
  refine Measurable.mul ?_ hm.eval_matrix
  simp only [coordinate_apply]
  fun_prop

/-- Array underlying the empirical covariance, with the row count last. -/
def draws (x : Sample (Fin a × I)) : Matrix I (Fin a) ℂ :=
  fun i k ↦ coordinate (k,i) x

theorem draws_gram (x : Sample (Fin a × I)) :
    gaussianProbeMatrix x = (a : ℝ)⁻¹ • (draws x * (draws x)ᴴ) := by
  rfl

omit [Fintype R] in
theorem absorb_entry (M : Matrix I R ℂ) (x : Sample (Fin a × (Fin 7 × I)))
    (z : Sample (Fin b × Fin 7)) (i : Fin a) (j : Fin b) (r : R) :
    ((draws x)ᴴ * (draws z ⊗ₖ M)) i (j,r) =
      ∑ d, absorb M x d (i,r) * coordinate (j,d) z := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, draws, absorb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

theorem absorb_sum (M : Matrix I R ℂ) (x : Sample (Fin a × (Fin 7 × I)))
    (z : Sample (Fin b × Fin 7)) :
    paired a (absorb M x) z =
      let H := (draws x)ᴴ * (draws z ⊗ₖ M)
      (Hᴴ * H).trace.re / ((a : ℝ) * b * 7) := by
  dsimp only
  rw [paired, Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply congrArg (fun t : ℝ ↦ t / ((a : ℝ) * b * 7))
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [absorb_entry, Complex.sq_norm]

theorem absorb_trace (M : Matrix I R ℂ) (x : Sample (Fin a × (Fin 7 × I)))
    (z : Sample (Fin b × Fin 7)) :
    paired a (absorb M x) z =
      gaussianProbeTrace (gaussianProbeMatrix z ⊗ₖ (M * Mᴴ)) x / 7 := by
  rw [absorb_sum, gaussianProbeTrace, draws_gram, draws_gram,
    Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.real_smul, Complex.re_ofReal_mul]
  dsimp only
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.conjTranspose_kronecker]
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, div_eq_mul_inv, mul_inv]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  ring

end PEPSProofs.ReadoutBorn.SevenBoundary
