import PEPSProofs.CheckerboardCurveGaussian

/-! Separate diagonal and off-diagonal contributions to the row Wick polynomial. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open PEPSProofs.BiasConstant (AllMoments)
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I]

def cbCurveP (x : I → ℝ) := ∑ i, x i ^ 2
def cbCurveH (x d : I → ℝ) := ∑ i, x i * d i
def cbCurveL (x d : I → ℝ) := ∑ i, x i * (1 - x i) ^ 2 * d i
def cbCurveRowCoeff (k : ℕ) (p a b : ℝ) := (1 - a) * (1 - b) * (1 + k / 2 * p - 4 * a + 2 * a ^ 2 + a * b)

variable {k : ℕ} {x : I → ℝ} {D : Matrix I I ℂ}

theorem cbCurve_tilt_trace (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hD : D.IsHermitian)
    (hd : D.trace = 0) :
    let B := checkerboardWhitenedInput (fun i ↦ 1 - x i) D
    let P := cbCurveDiag x
    let d := fun i ↦ (D i i).re
    B.trace = -(cbCurveH x d : ℂ) ∧
    (B * P).trace - (B * P * P).trace = (cbCurveL x d : ℂ) := by
  intro B P d
  have hc (i : I) := sub_nonneg.mpr (hx i).2
  have he (i : I) : B i i = ((1 - x i : ℝ) : ℂ) * D i i := by
    simp only [B, checkerboardWhitenedInput, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)]
  have hr (i : I) : (d i : ℂ) = D i i := hD.coe_re_apply_self i
  constructor
  · rw [show B.trace = _ from cbCurve_whitened_trace hc D]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
      Finset.sum_sub_distrib, cbCurveH, Complex.ofReal_sum, Complex.ofReal_mul, hr]
    exact congrArg (· - ∑ i, (x i : ℂ) * D i i) hd |>.trans (zero_sub _)
  · simp only [Matrix.trace, Matrix.diag_apply, P, cbCurveDiag, Matrix.mul_diagonal, he,
      ← sum_sub_distrib, cbCurveL, Complex.ofReal_sum, Complex.ofReal_mul, hr,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
    exact sum_congr rfl fun i _ ↦ by ring

theorem cbCurve_tilt_quadratic (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hD : D.IsHermitian)
    (p : ℝ) :
    let B := checkerboardWhitenedInput (fun i ↦ 1 - x i) D
    let P := cbCurveDiag x
    (B * B).trace * (1 + (k : ℂ) / 2 * (p : ℂ)) - 4 * (B * B * P).trace +
        2 * (B * B * P * P).trace + (B * P * B * P).trace =
      ((∑ i, ∑ j, cbCurveRowCoeff k p (x i) (x j) * ‖D i j‖ ^ 2 : ℝ) : ℂ) := by
  intro B P
  have hc (i : I) := sub_nonneg.mpr (hx i).2
  have hb : B.IsHermitian := cbCurve_whitened_hermitian _ hD
  have he (i j : I) : B i j * B j i = (((1 - x i) * (1 - x j) * ‖D i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← cbCurve_whitened_entry hc D i j, Complex.ofReal_pow, ← Complex.mul_conj']
    exact congrArg (B i j * ·) (hb.apply j i).symm
  simp only [Matrix.trace, Matrix.diag_apply, P, cbCurveDiag, Matrix.mul_diagonal]
  have hm (M : Matrix I I ℂ) (i : I) : (M * B) i i = ∑ j, M i j * B j i :=
    Matrix.mul_apply
  simp only [hm]
  simp only [Matrix.mul_diagonal, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm (B i j) (x j : ℂ) (B j i), he]
  unfold cbCurveRowCoeff
  push_cast
  ring

def cbCurveRowMain (k : ℕ) (x : I → ℝ) (D : Matrix I I ℂ) :=
  ∑ i, ∑ j, cbCurveRowCoeff k (cbCurveP x) (x i) (x j) * ‖D i j‖ ^ 2

def cbCurveRowCross (k : ℕ) (x d : I → ℝ) :=
  2 * k * cbCurveH x d * cbCurveL x d + (k : ℝ) ^ 2 / 2 * (cbCurveH x d) ^ 2 * cbCurveP x

theorem cbCurve_entries (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hD : D.IsHermitian)
    (hd : D.trace = 0) :
    (cbCurvePoly k (cbCurveDiag x) (checkerboardWhitenedInput (fun i ↦ 1 - x i) D)).re =
      cbCurveRowMain k x D + cbCurveRowCross k x (fun i ↦ (D i i).re) := by
  have hp : (cbCurveDiag x * cbCurveDiag x).trace = (cbCurveP x : ℂ) := by
    simp only [cbCurveDiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      Matrix.diagonal_apply_eq, cbCurveP, Complex.ofReal_sum, Complex.ofReal_mul, sq]
  obtain ⟨h₁, h₂⟩ := cbCurve_tilt_trace hx hD hd
  rw [cbCurvePoly, hp, cbCurve_tilt_quadratic hx hD, h₂, h₁]
  conv_rhs => rw [← Complex.ofReal_re (cbCurveRowMain k _ _ + _)]
  congr 1
  unfold cbCurveRowCross cbCurveRowMain
  push_cast
  ring

omit [DecidableEq I] in
theorem cbCurve_cross_pair {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (d : I → ℝ) :
    2 * (∑ i, a i * d i) * (∑ i, b i * d i) ≤
      (∑ i, a i * d i ^ 2) * (∑ i, b i) + (∑ i, a i) * ∑ i, b i * d i ^ 2 := by
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  linear_combination mul_nonneg (mul_nonneg (ha j) (hb i)) (sq_nonneg (d i - d j))

def cbCurveY (x : I → ℝ) := ∑ i, x i * (1 - x i) ^ 2
def cbCurveCrossCost (k : ℕ) (X P Y a : ℝ) := a * (k * (X * (1 - a) ^ 2 + Y) + (k : ℝ) ^ 2 / 2 * P * X)

omit [DecidableEq I] in
theorem cbCurve_cross_cost (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (d : I → ℝ) :
    cbCurveRowCross k x d ≤
      ∑ i, cbCurveCrossCost k (∑ j, x j) (cbCurveP x) (cbCurveY x) (x i) * d i ^ 2 := by
  have ha := fun i ↦ (hx i).1
  have hb := fun i ↦ mul_nonneg (ha i) (sq_nonneg (1 - x i))
  have hp : 0 ≤ cbCurveP x := sum_nonneg fun i _ ↦ sq_nonneg _
  have h := cbCurve_cross_pair ha hb d
  have h' := cbCurve_cross_pair ha ha d
  calc
    _ ≤ k * ((∑ i, x i * d i ^ 2) * cbCurveY x +
        (∑ i, x i) * ∑ i, x i * (1 - x i) ^ 2 * d i ^ 2) +
        (k : ℝ) ^ 2 / 2 * cbCurveP x * ((∑ i, x i * d i ^ 2) * ∑ i, x i) := by
      unfold cbCurveRowCross cbCurveH cbCurveL cbCurveY
      linear_combination mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k) +
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' hp)
          (show 0 ≤ (k : ℝ) ^ 2 / 4 by positivity)
    _ = _ := by
      rw [sum_mul, mul_sum _ _ (∑ i, x i), ← sum_add_distrib, mul_sum,
        sum_mul, mul_sum _ _ ((k : ℝ) ^ 2 / 2 * _), ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by unfold cbCurveCrossCost; ring

def cbCurveBoundaryTerm (k : ℕ) (X P a : ℝ) :=
  a * (3 * (1 - a) + k / 6 * (2 * X + 3 * P - X * a))

/-- Derivative of t times the normalizer Z times the boundary term, divided by Z. -/
def cbCurveBoundarySlope (k : ℕ) (X P Y a : ℝ) :=
  (1 - k * X) * cbCurveBoundaryTerm k X P a +
    a * (1 - a) * (3 * (1 - a) + k / 6 * (2 * X + 3 * P - X * a)) +
    a * (-3 * (a * (1 - a)) +
      k / 6 * (2 * (X - P) + 3 * (2 * (X - P - Y)) - ((X - P) * a + X * (a * (1 - a)))))

theorem cbCurve_diag_gap (hk : 3 ≤ (k : ℝ)) {a X P Y : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hp : a ^ 2 ≤ P) :
    cbCurveRowCoeff k P a a + cbCurveCrossCost k X P Y a + cbCurveBoundarySlope k X P Y a ≤
      1 + k / 2 * P := by
  have ha₀ := ha.1
  have hp₀ := (sq_nonneg a).trans hp
  have h₄ : a ^ 4 ≤ P := (pow_le_pow_of_le_one ha₀ ha.2 (by decide : 2 ≤ 4)).trans hp
  have he : 0 ≤ a * (a ^ 2 * (4 - 3 * a) +
      k / 6 * ((3 * X - 4 * a ^ 2) ^ 2 + 16 * (P - a ^ 4) + 5 * P + 3 * ((k : ℝ) - 3) * X ^ 2 +
        3 * (1 - a) * (P + k * X ^ 2)) / 3) := by
    have : 0 ≤ 4 - 3 * a := by linarith [ha.2]
    have := sub_nonneg.mpr ha.2
    have := sub_nonneg.mpr h₄
    have := sub_nonneg.mpr hk
    positivity
  unfold cbCurveRowCoeff cbCurveCrossCost cbCurveBoundarySlope cbCurveBoundaryTerm
  linear_combination he

theorem cbCurve_off_diag {a b P : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : 0 ≤ P) :
    cbCurveRowCoeff k P a b ≤ 1 + k / 2 * P := by
  have hc : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  have hl : (1 - a) * (1 - b) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hb.2) (sub_le_self _ ha.1)).trans (sub_le_self _ hb.1)
  unfold cbCurveRowCoeff
  refine le_trans (b := (1 - a) * (1 - b) * (1 + k / 2 * P))
    (mul_le_mul_of_nonneg_left ?_ hc) (mul_le_of_le_one_left (by positivity) hl)
  nlinarith [ha.1, mul_le_of_le_one_right ha.1 ha.2, mul_le_of_le_one_right ha.1 hb.2]

def cbCurveSlopeSum (k : ℕ) (x d : I → ℝ) :=
  ∑ i, cbCurveBoundarySlope k (∑ j, x j) (cbCurveP x) (cbCurveY x) (x i) * d i ^ 2

theorem cbCurve_main_gap (hk : 3 ≤ (k : ℝ)) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hD : D.IsHermitian) :
    let d := fun i ↦ (D i i).re
    cbCurveRowMain k x D + cbCurveRowCross k x d + cbCurveSlopeSum k x d ≤
      (1 + k / 2 * cbCurveP x) * ‖D‖ ^ 2 := by
  intro d
  have hp : 0 ≤ cbCurveP x := sum_nonneg fun _ _ ↦ sq_nonneg _
  apply le_trans (add_le_add_left (add_le_add_right (cbCurve_cross_cost (k := k) hx d) _) _)
  unfold cbCurveRowMain cbCurveSlopeSum
  rw [← sum_add_distrib, ← sum_add_distrib, Matrix.frobenius_norm_sq_eq_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  let c := cbCurveCrossCost k (∑ j, x j) (cbCurveP x) (cbCurveY x) (x i)
  let s := cbCurveBoundarySlope k (∑ j, x j) (cbCurveP x) (cbCurveY x) (x i)
  have he : ‖D i i‖ ^ 2 = d i ^ 2 := by
    have h : (d i : ℂ) = D i i := hD.coe_re_apply_self i
    rw [← h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hh (j : I) :
      cbCurveRowCoeff k (cbCurveP x) (x i) (x j) * ‖D i j‖ ^ 2 +
        (if j = i then c * d i ^ 2 + s * d i ^ 2 else 0) ≤
        (1 + k / 2 * cbCurveP x) * ‖D i j‖ ^ 2 := by
    split_ifs with h
    · subst j
      rw [he, ← add_mul, ← add_mul, ← add_assoc]
      exact mul_le_mul_of_nonneg_right (cbCurve_diag_gap hk (hx i)
        (single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))) (sq_nonneg _)
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_right (cbCurve_off_diag (hx i) (hx j) hp) (sq_nonneg _)
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← add_assoc, ← mul_sum, c, s]
    using sum_le_sum (fun j (_ : j ∈ univ) ↦ hh j)

end PEPSProofs.ReadoutBorn
