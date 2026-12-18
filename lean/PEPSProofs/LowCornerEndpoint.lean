import PEPSProofs.CheckerboardRootHaarSigned

/-! Endpoint form of the normalized derivative bound in fd:eq:lowdelete.
On a line segment the two endpoint derivatives are reciprocal positive
multiples of the secant. Their mean square therefore dominates its square. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate
noncomputable section

namespace PEPSProofs.LowCorner
open ReadoutBorn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tangent (z d : ℝ) (X H : E) := z⁻¹ • H - (d / z ^ 2) • X

theorem tangent_eq {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (X Y : E) :
    tangent z (z - w) X (X - Y) = (w / z) • (z⁻¹ • X - w⁻¹ • Y) := by
  unfold tangent
  match_scalars <;> field_simp
  ring

theorem endpoint_secant {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (X Y : E) :
    ‖z⁻¹ • X - w⁻¹ • Y‖ ^ 2 ≤
      (‖tangent z (z - w) X (X - Y)‖ ^ 2 + ‖tangent w (z - w) Y (X - Y)‖ ^ 2) / 2 := by
  have he : tangent w (z - w) Y (X - Y) = - tangent w (w - z) Y (Y - X) := by
    rw [← neg_sub w z, ← neg_sub Y X]
    simp only [tangent, smul_neg, neg_div, neg_smul]
    abel
  rw [he, norm_neg, tangent_eq hz hw, tangent_eq hw hz, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ w / z), Real.norm_of_nonneg (by positivity : 0 ≤ z / w),
    norm_sub_rev (w⁻¹ • Y)]
  have hpow : 2 ≤ (w / z) ^ 2 + (z / w) ^ 2 := by
    have hx : w / z * (z / w) = 1 := by field_simp
    nlinarith only [hx, sq_nonneg (w / z - z / w)]
  linarith only [mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖z⁻¹ • X - w⁻¹ • Y‖)]

variable {k : ℕ}

theorem tangent_sq {X H : Matrix (Fin k) (Fin k) ℂ} (hx : X.IsHermitian) (hh : H.IsHermitian)
    (z d : ℝ) :
    ‖tangent z d X H‖ ^ 2 =
      ‖H‖ ^ 2 / z ^ 2 + d ^ 2 * ‖X‖ ^ 2 / z ^ 4 - 2 * (d * (H * X).trace.re / z ^ 3) := by
  rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  simp only [tangent, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
    hx.eq, hh.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_mul_comm X H, Complex.sub_re,
    Complex.smul_re, smul_eq_mul]
  ring

variable [NeZero k]

open FrontierTracelessBasis

theorem projected_trace (X : Matrix (Fin k) (Fin k) ℂ) (a : Direction k) :
    (tracelessPart X * observable a).trace = (X * observable a).trace := by
  simp only [tracelessPart, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, observable_trace, smul_zero, sub_zero]

theorem projected_parseval (X : Matrix (Fin k) (Fin k) ℂ) :
    (∑ a : Direction k, ‖(X * observable a).trace‖ ^ 2) = ‖tracelessPart X‖ ^ 2 := by
  simpa only [projected_trace] using traceless_parseval _ (trace_tracelessPart X)

theorem traceless_le (X : Matrix (Fin k) (Fin k) ℂ) :
    ‖tracelessPart X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  rw [← projected_parseval, ← full_parseval X, Fintype.sum_option]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem projected_hermitian {X : Matrix (Fin k) (Fin k) ℂ} (h : X.IsHermitian) :
    (tracelessPart X).IsHermitian := by
  have hs : star X.trace = X.trace := by rw [← Matrix.trace_conjTranspose, h.eq]
  exact h.sub (Matrix.isHermitian_one.smul (by
    change star ((k : ℂ)⁻¹ * X.trace) = _
    rw [star_mul, hs, star_inv₀, star_natCast, mul_comm]))

theorem projected_sub (X Y : Matrix (Fin k) (Fin k) ℂ) :
    tracelessPart (X - Y) = tracelessPart X - tracelessPart Y := by
  simp only [tracelessPart, Matrix.trace_sub, mul_sub, sub_smul]
  abel

theorem projected_real (r : ℝ) (X : Matrix (Fin k) (Fin k) ℂ) :
    tracelessPart (r • X) = r • tracelessPart X := by
  simp only [tracelessPart, Matrix.trace_smul, mul_smul_comm, smul_sub, smul_assoc]

end PEPSProofs.LowCorner
