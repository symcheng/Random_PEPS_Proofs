import PEPSProofs.LowCornerMixedSecond
import PEPSProofs.LowCornerCost

/-! The actual spectator coefficients, with every denominator kept on the
same Gaussian draw. All Euclidean squares below are Frobenius squares. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ComplexConjugate Kronecker
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn FrontierParseval
open FrontierHaar (Endpoint BoundaryIndex BoundarySample BoundaryDirection boundaryHaar
  boundaryRotatedObservable boundaryFactor)

variable {D k : ℕ} (es : List (Endpoint D))

theorem rotated_hermitian (U : BoundarySample es) (a : BoundaryDirection es) :
    (boundaryRotatedObservable es U a).IsHermitian := by
  induction es with
  | nil => exact Matrix.isHermitian_one
  | cons e es ih =>
    have h : (e.rotated a.1 U.1).IsHermitian := by
      let X := FrontierHaar.bathLift e.bath (e.observable a.1)
      have hx : X.IsHermitian := FrontierHaar.bathLift_isHermitian e.bath (e.hermitian a.1)
      change (U.1.val * X * U.1.valᴴ)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hx.eq, ← Matrix.mul_assoc]
      rfl
    change (e.rotated a.1 U.1 ⊗ₖ boundaryRotatedObservable es U.2 a.2).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, h.eq, (ih U.2 a.2).eq]

variable {I : Type*} [Fintype I]

theorem output_sub (A B : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    deletionRowOutput (A - B) g = deletionRowOutput A g - deletionRowOutput B g := by
  simp only [deletionRowOutput, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

theorem output_hermitian {A : Matrix I I ℂ} (ha : A.IsHermitian) (g : Sample (Fin k × I)) :
    (deletionRowOutput A g).IsHermitian := by
  simp only [IsHermitian, deletionRowOutput, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, star_trivial, ha.eq, Matrix.mul_assoc]

theorem output_real {A : Matrix I I ℂ} (ha : A.IsHermitian) (g : Sample (Fin k × I)) :
    (deletionRowOutput A g).trace = ((deletionRowOutput A g).trace.re : ℂ) := by
  have he : conj (deletionRowOutput A g).trace = (deletionRowOutput A g).trace := by
    change star (deletionRowOutput A g).trace = _
    rw [← Matrix.trace_conjTranspose, (output_hermitian ha g).eq]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith only [hi])

omit [Fintype I] in
theorem coeff_sub (A B : Joint es I) (U : BoundarySample es) (a : BoundaryDirection es) :
    checkerboardSpectatorCoefficient es (A - B) U a =
      checkerboardSpectatorCoefficient es A U a - checkerboardSpectatorCoefficient es B U a := by
  let F := boundaryRotatedObservable es U a
  change readRight (A - B) F = readRight A F - readRight B F
  ext i j
  simp only [readRight_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [Fintype I] in
theorem coeff_hermitian {A : Joint es I} (ha : A.IsHermitian)
    (U : BoundarySample es) (a : BoundaryDirection es) :
    (checkerboardSpectatorCoefficient es A U a).IsHermitian := by
  exact readRight_isHermitian A ha _ (rotated_hermitian es U a)

variable [NeZero k]

def projected (A : Joint es I) (U : BoundarySample es)
    (g : Sample (Fin k × I)) (a : BoundaryDirection es) :=
  tracelessPart (deletionRowOutput (checkerboardSpectatorCoefficient es A U a) g)

theorem projected_diff (A B : Joint es I) (U : BoundarySample es)
    (g : Sample (Fin k × I)) (a : BoundaryDirection es) :
    projected es (A - B) U g a = projected es A U g a - projected es B U g a := by
  rw [projected, coeff_sub, output_sub, projected_sub]
  rfl

theorem projected_self {A : Joint es I} (ha : A.IsHermitian)
    (U : BoundarySample es) (g : Sample (Fin k × I)) (a : BoundaryDirection es) :
    (projected es A U g a).IsHermitian := by
  exact projected_hermitian (output_hermitian (coeff_hermitian es ha U a) g)

def square (A : Joint es I) (U : BoundarySample es) (g : Sample (Fin k × I)) :=
  ∑ a, ‖projected es A U g a‖ ^ 2

def slope (A S : Joint es I) (U : BoundarySample es) (g : Sample (Fin k × I)) (z d : ℝ) :=
  ∑ a, ‖tangent z d (projected es S U g a) (projected es A U g a)‖ ^ 2

def discrepancy (T R : Joint es I) (U : BoundarySample es) (g : Sample (Fin k × I)) (z w : ℝ) :=
  ∑ a, ‖z⁻¹ • projected es T U g a - w⁻¹ • projected es R U g a‖ ^ 2

theorem discrepancy_le (T R : Joint es I) (U : BoundarySample es) (g : Sample (Fin k × I))
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    discrepancy es T R U g z w ≤
      (slope es (T - R) T U g z (z - w) + slope es (T - R) R U g w (z - w)) / 2 := by
  unfold discrepancy slope
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [projected_diff]
  exact endpoint_secant hz hw _ _

theorem slope_eq {A S : Joint es I} (ha : A.IsHermitian) (hs : S.IsHermitian)
    (U : BoundarySample es) (g : Sample (Fin k × I)) (z d : ℝ) :
    slope es A S U g z d =
      square es A U g / z ^ 2 + d ^ 2 * square es S U g / z ^ 4 -
        2 * ((∑ a, d * (projected es A U g a * projected es S U g a).trace.re) / z ^ 3) := by
  simp only [slope, square, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ tangent_sq (projected_self es hs U g a)
    (projected_self es ha U g a) z d

theorem numerator_eq {E : Matrix I I ℂ} (he : E.IsHermitian) (A S : Joint es I)
    (U : BoundarySample es) (g : Sample (Fin k × I)) :
    cbSigned_numerator es E A S U g = ∑ a,
      (deletionRowOutput E g).trace.re * (projected es A U g a * projected es S U g a).trace.re := by
  rw [cbSigned_numerator, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cbSigned_cubic, output_real he, Complex.re_ofReal_mul, Complex.ofReal_re]
  rfl

theorem slope_signed {E : Matrix I I ℂ} (he : E.IsHermitian) {A S : Joint es I}
    (ha : A.IsHermitian) (hs : S.IsHermitian) (U : BoundarySample es)
    (g : Sample (Fin k × I)) (z : ℝ) :
    let d := (deletionRowOutput E g).trace.re
    let p := square es A U g / z ^ 2 + d ^ 2 * square es S U g / z ^ 4
    let r := cbSigned_numerator es E A S U g / z ^ 3
    slope es A S U g z d = p - 2 * r ∧ |r| ≤ p := by
  intro d p r
  have hh : slope es A S U g z d = p - 2 * r := by
    unfold r
    rw [slope_eq es ha hs, numerator_eq es he]
  have hn : slope es A S U g z (-d) = p + 2 * r := by
    unfold r
    rw [slope_eq es ha hs, numerator_eq es he]
    simp only [neg_sq, neg_mul, Finset.sum_neg_distrib, neg_div, mul_neg, sub_neg_eq_add]
    rfl
  have h₁ : 0 ≤ slope es A S U g z d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₂ : 0 ≤ slope es A S U g z (-d) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hh] at h₁
  rw [hn] at h₂
  exact ⟨hh, abs_le.mpr ⟨by linarith only [h₁, h₂], by linarith only [h₁, h₂]⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → BoundarySample es}
    {g : Ω → Sample (Fin k × I)}

omit [NeZero k] in
theorem output_measurable {A : Ω → Matrix I I ℂ} (ha : Measurable A) (hg : Measurable g) :
    Measurable fun q ↦ deletionRowOutput (A q) (g q) := by
  have he (i j : I) : Measurable fun q ↦ A q i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ha)
  have hc (i : Fin k × I) : Measurable (fun q ↦ coordinate i (g q)) := by
    have h : Measurable (fun x : Sample (Fin k × I) ↦ coordinate i x) := by
      simp only [coordinate_apply]
      fun_prop
    exact h.comp hg
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [deletionRowOutput, Matrix.smul_apply, Matrix.mul_apply, deletionGaussianRows,
    Matrix.conjTranspose_apply]
  fun_prop

theorem projected_measurable (hW : Measurable W) (hg : Measurable g)
    (A : Joint es I) (a : BoundaryDirection es) :
    Measurable fun q ↦ projected es A (W q) (g q) a := by
  have hm := output_measurable ((coefficient_continuous es A a).measurable.comp hW) hg
  apply Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have he (l r) := (measurable_pi_apply r).comp ((measurable_pi_apply l).comp hm)
  simp only [Function.comp_def] at he
  simp only [projected, tracelessPart, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
    Matrix.smul_apply]
  fun_prop

theorem square_measurable (hW : Measurable W) (hg : Measurable g) (A : Joint es I) :
    Measurable fun q ↦ square es A (W q) (g q) := by
  refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
  have hm := projected_measurable es hW hg A a
  have he (l r) := (measurable_pi_apply r).comp ((measurable_pi_apply l).comp hm)
  simp only [Function.comp_def] at he
  simp only [Matrix.frobenius_norm_sq_eq_sum]
  fun_prop

theorem numerator_measurable (hW : Measurable W) (hg : Measurable g) {E : Matrix I I ℂ}
    (he : E.IsHermitian) (A S : Joint es I) :
    Measurable fun q ↦ cbSigned_numerator es E A S (W q) (g q) := by
  simp_rw [numerator_eq es he]
  refine Finset.measurable_fun_sum _ fun a _ ↦ ((cbSigned_measurable_trace E).comp hg).mul ?_
  have hm (B : Joint es I) (l r) := (measurable_pi_apply r).comp
    ((measurable_pi_apply l).comp (projected_measurable es hW hg B a))
  simp only [Function.comp_def] at hm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

theorem discrepancy_measurable (hW : Measurable W) (hg : Measurable g) (T R : Joint es I)
    {z w : Ω → ℝ} (hz : Measurable z) (hw : Measurable w) :
    Measurable fun q ↦ discrepancy es T R (W q) (g q) (z q) (w q) := by
  refine Finset.measurable_fun_sum _ fun a _ ↦ ?_
  have hm (B : Joint es I) (l r) := (measurable_pi_apply r).comp
    ((measurable_pi_apply l).comp (projected_measurable es hW hg B a))
  simp only [Function.comp_def] at hm
  simp only [Matrix.frobenius_norm_sq_eq_sum, Matrix.sub_apply, Matrix.smul_apply]
  fun_prop

end PEPSProofs.LowCorner
