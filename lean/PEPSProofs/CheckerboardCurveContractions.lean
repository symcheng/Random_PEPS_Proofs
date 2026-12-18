import PEPSProofs.CheckerboardCurveWick
import PEPSProofs.CheckerboardSignedWick

/-! Turn the Wick recurrence into a recurrence for the trace and the
entries of the traceless part on the original Gaussian rows. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

open scoped Kronecker

variable {I : Type*} [Fintype I] {k : ℕ} [NeZero k]

def cbCurveCoeff (H : Matrix (Fin k) (Fin k) ℂ) (A : Matrix I I ℂ) :=
  (k : ℂ)⁻¹ • (Hᵀ ⊗ₖ A)

omit [NeZero k] in
theorem cbCurve_coeff_form (H : Matrix (Fin k) (Fin k) ℂ) (A : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    cbCurveForm (cbCurveCoeff H A) g = (deletionRowOutput A g * H).trace := by
  rw [← deletionRowOutput_pairing]
  unfold cbCurveForm
  congr 1
  funext q
  simp only [cbCurveCoeff, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, deletionRowCoefficient, Fintype.card_fin]
  ring

theorem cbCurve_coeff_trace (A : Matrix I I ℂ) :
    (cbCurveCoeff (k := k) 1 A).trace = A.trace := by
  rw [cbCurveCoeff, Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker,
    Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel_left₀]
  exact_mod_cast NeZero.ne k

omit [NeZero k] in
theorem cbCurve_coeff_mul (H : Matrix (Fin k) (Fin k) ℂ) (A M : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    cbCurveForm (cbCurveCoeff H A * cbCurveCoeff 1 M) g =
      (k : ℂ)⁻¹ * cbCurveForm (cbCurveCoeff H (A * M)) g := by
  have he : cbCurveCoeff H A * cbCurveCoeff 1 M =
      (k : ℂ)⁻¹ • cbCurveCoeff H (A * M) := by
    rw [cbCurveCoeff, cbCurveCoeff, cbCurveCoeff, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, Matrix.transpose_one, Matrix.mul_one]
  rw [he]
  simp only [cbCurveForm, deletionRawQuadratic, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

def cbCurvePick (i j : Fin k) := tracelessPart (Matrix.single j i (1 : ℂ))

theorem cbCurve_pick (A : Matrix I I ℂ) (g : Sample (Fin k × I)) (i j : Fin k) :
    cbCurveForm (cbCurveCoeff (cbCurvePick i j) A) g =
      tracelessPart (deletionRowOutput A g) i j := by
  rw [cbCurve_coeff_form]
  simp only [cbCurvePick, tracelessPart, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_mul_single, MulOpposite.op_one,
    one_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, Ne.symm]

omit [NeZero k] in
theorem cbCurve_pick_trace (M : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    cbCurveForm (cbCurveCoeff 1 M) g = (deletionRowOutput M g).trace := by
  rw [cbCurve_coeff_form, Matrix.mul_one]

def cbCurveIndex (A B : Matrix I I ℂ) (p : Fin k × Fin k) (g : Sample (Fin k × I)) :=
  tracelessPart (deletionRowOutput A g) p.1 p.2 *
    tracelessPart (deletionRowOutput B g) p.2 p.1

theorem cbCurve_index_mean (A B : Matrix I I ℂ) {f : Sample (Fin k × I) → ℂ}
    (hf : AllMoments (law (Fin k × I)) f) :
    (∫ g, f g * cbCurvePair (deletionRowOutput A g) (deletionRowOutput B g) ∂law (Fin k × I)) =
      ∑ p, ∫ g, f g * cbCurveIndex A B p g ∂law (Fin k × I) := by
  have he (g : Sample (Fin k × I)) :
      f g * cbCurvePair (deletionRowOutput A g) (deletionRowOutput B g) =
        ∑ p, f g * cbCurveIndex A B p g := by
    simp only [cbCurvePair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, cbCurveIndex, Finset.mul_sum]
  simp_rw [he]
  refine integral_finsetSum _ fun p _ ↦ memLp_one_iff_integrable.mp ?_
  exact (hf.mul ((cbCurve_Q_moments A p.1 p.2).mul (cbCurve_Q_moments B p.2 p.1))) 1 (by simp)

def cbCurveTwo (k : ℕ) [NeZero k] (A B : Matrix I I ℂ) :=
  ∫ g, cbCurvePair (deletionRowOutput A g) (deletionRowOutput B g) ∂law (Fin k × I)

def cbCurveThree (k : ℕ) [NeZero k] (C A B : Matrix I I ℂ) :=
  ∫ g, (deletionRowOutput C g).trace *
    cbCurvePair (deletionRowOutput A g) (deletionRowOutput B g) ∂law (Fin k × I)

def cbCurveFour (k : ℕ) [NeZero k] (C D A B : Matrix I I ℂ) :=
  ∫ g, (deletionRowOutput C g).trace * (deletionRowOutput D g).trace *
    cbCurvePair (deletionRowOutput A g) (deletionRowOutput B g) ∂law (Fin k × I)

theorem cbCurve_two_index (A B : Matrix I I ℂ) :
    cbCurveTwo k A B = ∑ p, ∫ g, cbCurveIndex A B p g ∂law (Fin k × I) := by
  simpa only [one_mul, cbCurveTwo] using cbCurve_index_mean A B (k := k)
    (f := fun _ ↦ 1) (fun _ _ ↦ memLp_const _)

theorem cbCurve_three_index (C A B : Matrix I I ℂ) :
    cbCurveThree k C A B = ∑ p, ∫ g, (deletionRowOutput C g).trace *
      cbCurveIndex A B p g ∂law (Fin k × I) := by
  exact cbCurve_index_mean A B (cbCurve_trace_moments C)

theorem cbCurve_four_index (C D A B : Matrix I I ℂ) :
    cbCurveFour k C D A B = ∑ p, ∫ g, (deletionRowOutput C g).trace *
      (deletionRowOutput D g).trace * cbCurveIndex A B p g ∂law (Fin k × I) := by
  exact cbCurve_index_mean A B ((cbCurve_trace_moments C).mul (cbCurve_trace_moments D))

variable [DecidableEq I]

theorem cbCurve_three_reduce (C A B : Matrix I I ℂ) :
    cbCurveThree k C A B = C.trace * cbCurveTwo k A B +
      (k : ℂ)⁻¹ * (cbCurveTwo k (A * C) B + cbCurveTwo k A (B * C)) := by
  simp only [cbCurve_three_index, cbCurve_two_index, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have he := cbCurve_wick_three (cbCurveCoeff 1 C)
    (cbCurveCoeff (cbCurvePick p.1 p.2) A) (cbCurveCoeff (cbCurvePick p.2 p.1) B)
  simp only [cbCurve_coeff_trace, cbCurve_coeff_mul, cbCurve_pick_trace, cbCurve_pick,
    mul_assoc, mul_left_comm _ (k : ℂ)⁻¹, integral_const_mul, ← mul_add] at he
  exact he

theorem cbCurve_four_reduce (C D A B : Matrix I I ℂ) :
    cbCurveFour k C D A B = C.trace * cbCurveThree k D A B +
      (k : ℂ)⁻¹ * (cbCurveThree k (D * C) A B + cbCurveThree k D (A * C) B +
        cbCurveThree k D A (B * C)) := by
  simp only [cbCurve_four_index, cbCurve_three_index, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have he := cbCurve_wick_four (cbCurveCoeff 1 C) (cbCurveCoeff 1 D)
    (cbCurveCoeff (cbCurvePick p.1 p.2) A) (cbCurveCoeff (cbCurvePick p.2 p.1) B)
  simp only [cbCurve_coeff_trace, cbCurve_coeff_mul, cbCurve_pick_trace, cbCurve_pick,
    mul_assoc, mul_left_comm _ (k : ℂ)⁻¹, integral_const_mul, ← mul_add] at he
  simp only [mul_assoc]
  exact he

theorem cbCurve_three_eval (C A B : Matrix I I ℂ) :
    cbCurveThree k C A B =
      (1 - ((k : ℂ) ^ 2)⁻¹) * (A * (C.trace • B + (k : ℂ)⁻¹ • (C * B + B * C))).trace := by
  exact checkerboard_signedWick C A B

theorem cbCurve_two_eval (A B : Matrix I I ℂ) :
    cbCurveTwo k A B = (1 - ((k : ℂ) ^ 2)⁻¹) * (A * B).trace := by
  have he := cbCurve_three_reduce (k := k) 1 A B
  rw [cbCurve_three_eval] at he
  simp only [Matrix.trace_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at he
  have hn : (Fintype.card I : ℂ) + 2 * (k : ℂ)⁻¹ ≠ 0 := by
    have hk := NeZero.pos k
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_inv] using
      Complex.ofReal_ne_zero.mpr (show (Fintype.card I : ℝ) + 2 * (k : ℝ)⁻¹ ≠ 0 by positivity)
  apply mul_left_cancel₀ hn
  linear_combination -he

theorem cbCurve_four_eval (A B : Matrix I I ℂ) :
    cbCurveFour k B B A A =
      (1 - ((k : ℂ) ^ 2)⁻¹) * ((B.trace ^ 2 + (k : ℂ)⁻¹ * (B * B).trace) * (A * A).trace +
        4 * (k : ℂ)⁻¹ * B.trace * (B * A * A).trace +
        2 * ((k : ℂ)⁻¹) ^ 2 * (2 * (B * B * A * A).trace + (B * A * B * A).trace)) := by
  rw [cbCurve_four_reduce]
  simp only [cbCurve_three_eval, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul, ← Matrix.mul_assoc]
  have h (C : Matrix I I ℂ) : (A * C * A).trace = (C * A * A).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h' (C : Matrix I I ℂ) : (A * A * C).trace = (C * A * A).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h B, h' B, Matrix.mul_assoc A B B, h (B * B), Matrix.mul_assoc (A * A) B B,
    h' (B * B), Matrix.mul_assoc A B A, Matrix.mul_assoc A (B * A), Matrix.trace_mul_comm A (B * A * B)]
  ring

theorem cbCurve_three_cross (A B : Matrix I I ℂ) :
    cbCurveThree k B B A =
      (1 - ((k : ℂ) ^ 2)⁻¹) * (B.trace * (B * A).trace +
        2 * (k : ℂ)⁻¹ * (B * B * A).trace) := by
  rw [cbCurve_three_eval]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (B * A) B, ← Matrix.mul_assoc]
  ring

end PEPSProofs.ReadoutBorn
