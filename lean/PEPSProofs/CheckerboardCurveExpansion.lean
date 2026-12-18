import PEPSProofs.CheckerboardCurveLaplace

/-! The three Wick terms on the same rows. Keeping their traces complex
until the last step permits use of the Gaussian pairing formulas. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {k : ℕ} [NeZero k]

def cbCurvePair (X Y : Matrix (Fin k) (Fin k) ℂ) :=
  (tracelessPart X * tracelessPart Y).trace

theorem cbCurve_pair_expand (X Y : Matrix (Fin k) (Fin k) ℂ) :
    let r := X.trace
    let a := Y.trace
    ((r • Y - a • X) * (r • Y - a • X)).trace =
      r ^ 2 * cbCurvePair Y Y - 2 * r * (a * cbCurvePair Y X) + a ^ 2 * cbCurvePair X X := by
  intro r a
  have he : r • Y - a • X = r • tracelessPart Y - a • tracelessPart X := by
    simp only [tracelessPart, smul_sub, smul_smul, r, a]
    rw [show X.trace * ((k : ℂ)⁻¹ * Y.trace) = Y.trace * ((k : ℂ)⁻¹ * X.trace) by ring]
    abel
  rw [he]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, cbCurvePair]
  rw [Matrix.trace_mul_comm (tracelessPart X) (tracelessPart Y)]
  ring

theorem cbCurve_hessian_expand {X Y : Matrix (Fin k) (Fin k) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hr : 0 < X.trace.re) :
    cbCurveHessian X Y =
      (cbCurvePair Y Y).re / X.trace.re -
        2 * ((Y.trace * cbCurvePair Y X).re / X.trace.re ^ 2) +
        (Y.trace ^ 2 * cbCurvePair X X).re / X.trace.re ^ 3 := by
  have ht (Z : Matrix (Fin k) (Fin k) ℂ) (hz : Z.IsHermitian) : IsSelfAdjoint Z.trace := by
    change star Z.trace = _
    rw [← Matrix.trace_conjTranspose, hz.eq]
  have hh := (hY.smul (ht X hX)).sub (hX.smul (ht Y hY))
  have he : ((X.trace.re : ℝ) : ℂ) = X.trace := by
    have h := congrArg Complex.im (show star X.trace = X.trace from ht X hX)
    rw [Complex.star_def, Complex.conj_im] at h
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  rw [cbCurveHessian, ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    hh.eq, cbCurve_pair_expand]
  rw [← he, ← Complex.ofReal_pow, Complex.add_re, Complex.sub_re,
    Complex.re_ofReal_mul, mul_assoc (2 : ℂ), two_mul, Complex.add_re, ← two_mul,
    Complex.re_ofReal_mul]
  simp only [Complex.ofReal_re]
  field_simp

def cbCurveWickTwo (D : Matrix I I ℂ) (g : Sample (Fin k × I)) :=
  (cbCurvePair (deletionRowOutput D g) (deletionRowOutput D g)).re

def cbCurveWickThree (S D : Matrix I I ℂ) (g : Sample (Fin k × I)) :=
  let Y := deletionRowOutput D g
  (Y.trace * cbCurvePair Y (deletionRowOutput S g)).re

def cbCurveWickFour (S D : Matrix I I ℂ) (g : Sample (Fin k × I)) :=
  let X := deletionRowOutput S g
  ((deletionRowOutput D g).trace ^ 2 * cbCurvePair X X).re

omit [NeZero k] in
theorem cbCurve_output_hermitian {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (g : Sample (Fin k × I)) : (deletionRowOutput A g).IsHermitian := by
  simp only [deletionRowOutput, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_trivial, hA.eq, Matrix.mul_assoc]

omit [NeZero k] in
theorem cbCurve_trace_moments (A : Matrix I I ℂ) :
    AllMoments (law (Fin k × I)) (fun g ↦ (deletionRowOutput A g).trace) :=
  AllMoments.sum _ fun i _ ↦ cbCurve_output_moments A i i

theorem cbCurve_Q_moments (A : Matrix I I ℂ) (i j : Fin k) :
    AllMoments (law (Fin k × I)) (fun g ↦ (tracelessPart (deletionRowOutput A g)) i j) := by
  simp only [tracelessPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  intro p hp
  exact (cbCurve_output_moments A i j p hp).sub
    (((cbCurve_trace_moments A p hp).const_mul _).mul_const _)

theorem cbCurve_pair_moments (A B : Matrix I I ℂ) :
    AllMoments (law (Fin k × I)) (fun g ↦
      cbCurvePair (deletionRowOutput A g) (deletionRowOutput B g)) := by
  simp only [cbCurvePair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact AllMoments.sum _ fun i _ ↦ AllMoments.sum _ fun j _ ↦
    (cbCurve_Q_moments A i j).mul (cbCurve_Q_moments B j i)

theorem cbCurve_wick_moments (S D : Matrix I I ℂ) :
    let μ := law (Fin k × I)
    AllMoments μ (cbCurveWickTwo D) ∧ AllMoments μ (cbCurveWickThree S D) ∧
      AllMoments μ (cbCurveWickFour S D) := by
  intro μ
  have hr {f : Sample (Fin k × I) → ℂ} (h : AllMoments μ f) :
      AllMoments μ (fun g ↦ (f g).re) :=
    fun p hp ↦ (memLp_re_im_iff.mpr (h p hp)).1
  have ht := cbCurve_trace_moments (k := k) D
  refine ⟨hr (cbCurve_pair_moments D D), hr (ht.mul (cbCurve_pair_moments D S)), ?_⟩
  apply hr (f := fun g ↦ (deletionRowOutput D g).trace ^ 2 *
    cbCurvePair (deletionRowOutput S g) (deletionRowOutput S g))
  simp only [sq]
  exact (ht.mul ht).mul (cbCurve_pair_moments S S)

def cbCurveExpanded (k : ℕ) [NeZero k] (S D : Matrix I I ℂ) (t : ℝ) :=
  let μ := law (Fin k × I)
  let r := cbCurveRead (k := k) S
  cbCurveLaplace μ r (cbCurveWickTwo D) 0 t -
    2 * cbCurveLaplace μ r (cbCurveWickThree S D) 1 t +
    (1 / 2) * cbCurveLaplace μ r (cbCurveWickFour S D) 2 t

theorem cbCurve_expanded [DecidableEq I] (hk : 4 < k) {S D : Matrix I I ℂ}
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) :
    IntegrableOn (cbCurveExpanded k S D) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, cbCurveExpanded k S D t) = ∫ g, cbCurveRows S D g ∂law (Fin k × I) := by
  obtain ⟨ha, hb, hc⟩ := cbCurve_wick_moments (k := k) S D
  obtain ⟨h₀, he₀⟩ := cbCurve_laplace_term hk hS hs ha (by decide : 0 ≤ 2)
  obtain ⟨h₁, he₁⟩ := cbCurve_laplace_term hk hS hs hb (by decide : 1 ≤ 2)
  obtain ⟨h₂, he₂⟩ := cbCurve_laplace_term hk hS hs hc (by decide : 2 ≤ 2)
  have hi := h₀.sub (h₁.const_mul 2)
  refine ⟨hi.add (h₂.const_mul (1 / 2)), ?_⟩
  dsimp only [cbCurveExpanded]
  erw [integral_add hi (h₂.const_mul (1 / 2)), integral_sub h₀ (h₁.const_mul 2)]
  rw [integral_const_mul, integral_const_mul, he₀, he₁, he₂]
  norm_num [Nat.factorial]
  have h₃ := cbCurve_ratio_lower hk hS hs ha (by decide : 1 ≤ 3)
  have h₄ := cbCurve_ratio_lower hk hS hs hb (by decide : 2 ≤ 3)
  have h₅ := cbCurve_ratio_lower hk hS hs hc (by decide : 3 ≤ 3)
  simp only [pow_one] at h₃
  rw [← mul_assoc (1 / 2 : ℝ), one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_mul, ← integral_const_mul, ← integral_sub h₃ (h₄.const_mul 2)]
  erw [← integral_add (h₃.sub (h₄.const_mul 2)) h₅]
  refine integral_congr_ae ((cbCurve_read_pos hk hS hs).mono fun g hg ↦ ?_)
  exact (cbCurve_hessian_expand (cbCurve_output_hermitian hS.isHermitian g)
    (cbCurve_output_hermitian hD g) hg).symm

end PEPSProofs.ReadoutBorn
