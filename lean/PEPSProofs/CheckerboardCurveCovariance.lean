import PEPSProofs.CheckerboardCurveRadial
import PEPSProofs.CheckerboardSpectatorBound

/-! Restoring the second denominator at fixed tilt. Work in the
reference eigenbasis and allow zero eigenvalues in both inputs. -/

open MeasureTheory Finset Matrix
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I] {u : I → ℝ} {a : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem cbCurve_covariance (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a) (i : I) :
    let c := checkerboardRayCovariance u a i
    0 < c ∧ c ≤ 1 ∧ (1 - c) ^ 2 ≤ (a * u i / 2) * (1 - c ^ 2) := by
  intro c
  have h := mul_nonneg ha (hu i)
  have hc : 0 < c := inv_pos.mpr (by linarith : 0 < 1 + a * u i)
  have hl : c ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right h)
  refine ⟨hc, hl, ?_⟩
  have he : a * u i * c = 1 - c := by
    have h₁ : (1 + a * u i) * c = 1 := mul_inv_cancel₀ (by linarith)
    linarith
  linear_combination -(1 - c) * he + mul_nonneg h (sq_nonneg (1 - c)) / 2

theorem cbCurve_whitened_entry {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (A : Matrix I I ℂ) (i j : I) :
    ‖checkerboardWhitenedInput c A i j‖ ^ 2 = c i * c j * ‖A i j‖ ^ 2 := by
  simp only [checkerboardWhitenedInput, Matrix.diagonal_mul, Matrix.mul_diagonal,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hc _)]
  ring

theorem cbCurve_diagonal_loss {c : I → ℝ} (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    (A : Matrix I I ℂ) :
    (∑ i, (1 - c i ^ 2) * ‖A i i‖ ^ 2) ≤ ‖A‖ ^ 2 - ‖checkerboardWhitenedInput c A‖ ^ 2 := by
  have h := cbWard_diagonal_loss (fun p : I × I ↦ A p.1 p.2) (fun i ↦ 1 - c i)
    (fun i ↦ ⟨sub_nonneg.mpr (hc i).2, sub_le_self _ (hc i).1⟩)
  simp only [cbWardDiag, cbWardSize, Fintype.sum_prod_type, sub_sub_cancel, Complex.normSq_eq_norm_sq] at h
  have hd : (∑ i, (1 - c i ^ 2) * ‖A i i‖ ^ 2) =
      2 * (∑ i, (1 - c i) * ‖A i i‖ ^ 2) - ∑ i, (1 - c i) ^ 2 * ‖A i i‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [hd, Matrix.frobenius_norm_sq_eq_sum, cbCurve_whitened_entry (fun i ↦ (hc i).1)]
  linarith only [h]

theorem cbCurve_whitened_trace {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (A : Matrix I I ℂ) :
    (checkerboardWhitenedInput c A).trace = ∑ i, (c i : ℂ) * A i i := by
  simp only [Matrix.trace, Matrix.diag_apply, checkerboardWhitenedInput,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)]

/-- The change of trace is paid for by the lost diagonal energy.
The input need not be Hermitian here. -/
theorem cbCurve_trace_loss (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 1) (ha : 0 ≤ a)
    (D : Matrix I I ℂ) (hD : D.trace = 0) :
    let X := checkerboardWhitenedInput (checkerboardRayCovariance u a) D
    ‖X.trace‖ ^ 2 ≤ a / 2 * (‖D‖ ^ 2 - ‖X‖ ^ 2) := by
  intro X
  let c := checkerboardRayCovariance u a
  have hc (i : I) : c i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(cbCurve_covariance hu ha i).1.le, (cbCurve_covariance hu ha i).2.1⟩
  have hc₂ (i : I) : 0 ≤ 1 - c i ^ 2 := by nlinarith [(hc i).1, (hc i).2]
  have he : -X.trace = ∑ i, ((1 - c i : ℝ) : ℂ) * D i i := by
    rw [show X = checkerboardWhitenedInput c D from rfl,
      cbCurve_whitened_trace (fun i ↦ (hc i).1)]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, sum_sub_distrib]
    change _ = D.trace - _
    rw [hD, zero_sub]
  have hn : ‖X.trace‖ ≤ ∑ i, (1 - c i) * ‖D i i‖ := by
    rw [← norm_neg, he]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hc i).2)]
  have H := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun i ↦ a / 2 * u i) (g := fun i ↦ (1 - c i ^ 2) * ‖D i i‖ ^ 2)
    (r := fun i ↦ (1 - c i) * ‖D i i‖)
    (fun i _ ↦ mul_nonneg (by positivity) (hu i))
    (fun i _ ↦ mul_nonneg (hc₂ i) (sq_nonneg _)) (fun i _ ↦ by
      rw [mul_pow, ← mul_assoc, div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (cbCurve_covariance hu ha i).2.2 (sq_nonneg _))
  rw [← mul_sum, ht, mul_one] at H
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (H.trans (mul_le_mul_of_nonneg_left (cbCurve_diagonal_loss hc D) (by positivity)))

theorem cbCurve_loss_nonneg (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a)
    (A : Matrix I I ℂ) :
    0 ≤ ‖A‖ ^ 2 - ‖checkerboardWhitenedInput (checkerboardRayCovariance u a) A‖ ^ 2 := by
  have hc (i : I) := cbCurve_covariance hu ha i
  refine le_trans ?_ (cbCurve_diagonal_loss (fun i ↦ ⟨(hc i).1.le, (hc i).2.1⟩) A)
  exact sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr
    (pow_le_one₀ (hc i).1.le (hc i).2.1)) (sq_nonneg _)

theorem cbCurve_energy_cs {x y e C : ℝ} (he : 0 ≤ e) (hc : 0 ≤ C) (hy : y ^ 2 ≤ C * e) :
    (x + y) ^ 2 ≤ (1 + C) * (x ^ 2 + e) := by
  have h : 2 * x * y ≤ C * x ^ 2 + e := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg (C * x ^ 2 - e), mul_le_mul_of_nonneg_left hy (sq_nonneg x)]
  linarith

theorem cbCurve_centered_energy (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 1) (ha : 0 ≤ a)
    (D σ : Matrix I I ℂ) (hD : D.trace = 0) :
    let X := checkerboardWhitenedInput (checkerboardRayCovariance u a) D
    ‖X - X.trace • σ‖ ^ 2 ≤ (1 + a * ‖σ‖ ^ 2 / 2) * ‖D‖ ^ 2 := by
  intro X
  have hl := cbCurve_loss_nonneg hu ha D
  have hc : (‖X.trace‖ * ‖σ‖) ^ 2 ≤ a * ‖σ‖ ^ 2 / 2 * (‖D‖ ^ 2 - ‖X‖ ^ 2) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (cbCurve_trace_loss hu ht ha D hD)
      (sq_nonneg ‖σ‖)).trans_eq (by change a / 2 * (‖D‖ ^ 2 - ‖X‖ ^ 2) * _ = _; ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le X (X.trace • σ)) 2).trans ?_
  rw [norm_smul]
  exact (cbCurve_energy_cs (x := ‖X‖) hl (by positivity) hc).trans_eq (by unfold X; ring)

omit [DecidableEq I] in
theorem cbCurve_reciprocal (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a) {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    let b := checkerboardRayWhitenedTrace u p a
    0 < b ∧ b⁻¹ ≤ 1 + a * ∑ i, p i * u i := by
  intro b
  have h (i) : 0 < 1 + a * u i := by have := hu i; positivity
  have H := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun i ↦ checkerboardRayCovariance u a i * p i)
    (g := fun i ↦ p i * (1 + a * u i)) (r := p)
    (fun i _ ↦ mul_nonneg (inv_pos.mpr (h i)).le (hp i))
    (fun i _ ↦ mul_nonneg (hp i) (h i).le) (fun i _ ↦ by
      unfold checkerboardRayCovariance
      exact le_of_eq (by field_simp [(h i).ne']))
  simp only [mul_add, mul_one, mul_left_comm (p _) a, sum_add_distrib, ← mul_sum, hs, one_pow] at H
  have hc : 1 ≤ b * (1 + a * ∑ i, p i * u i) := by rw [mul_add, mul_one]; exact H
  have hb : 0 < b := by
    have hm := sum_nonneg (s := univ) fun i _ ↦ mul_nonneg (hp i) (hu i)
    by_contra! h'
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h' (by positivity :
      0 ≤ 1 + a * ∑ i, p i * u i))) (zero_lt_one.trans_le hc)
  exact ⟨hb, (inv_le_iff_one_le_mul₀ hb).mpr (by rw [mul_comm]; exact hc)⟩

theorem cbCurve_inverse_trace (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a)
    {S : Matrix I I ℂ} (hS : S.PosSemidef) (hs : S.trace = 1) :
    let b := (checkerboardWhitenedInput (checkerboardRayCovariance u a) S).trace.re
    0 < b ∧ b⁻¹ ≤ 1 + a * Real.sqrt (‖S‖ ^ 2 * ∑ i, u i ^ 2) := by
  let p (i : I) := (S i i).re
  have hp (i : I) : 0 ≤ p i := (Complex.nonneg_iff.mp (hS.diag_nonneg (i := i))).1
  have ht : ∑ i, p i = 1 := by
    simpa only [p, Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re hs
  have hd : ∑ i, p i ^ 2 ≤ ‖S‖ ^ 2 := by
    refine (sum_le_sum (s := univ) fun i _ ↦ (show p i ^ 2 ≤ Complex.normSq (S i i) by
      rw [sq]; exact Complex.re_sq_le_normSq (S i i))).trans ?_
    simpa only [cbWardSize, Fintype.sum_prod_type, Matrix.frobenius_norm_sq_eq_sum,
      Complex.normSq_eq_norm_sq] using cbWard_diag_le (fun i : I × I ↦ S i.1 i.2)
  have hc : ∑ i, p i * u i ≤ Real.sqrt (‖S‖ ^ 2 * ∑ i, u i ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    exact (sum_mul_sq_le_sq_mul_sq univ p u).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hb := cbCurve_reciprocal hu ha hp ht
  have he : checkerboardRayWhitenedTrace u p a =
      (checkerboardWhitenedInput (checkerboardRayCovariance u a) S).trace.re :=
    checkerboardRayWhitenedTrace_eq_sqrt_trace u hu S ha
  dsimp only
  rw [← he]
  exact ⟨hb.1, hb.2.trans (by gcongr)⟩

def cbCurveNormalized (M : Matrix I I ℂ) := (M.trace.re)⁻¹ • M

theorem cbCurve_normalized (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a)
    {S : Matrix I I ℂ} (hS : S.PosSemidef) (hs : S.trace = 1) :
    let M := checkerboardWhitenedInput (checkerboardRayCovariance u a) S
    let σ := cbCurveNormalized M
    let v := 1 + a * Real.sqrt (‖S‖ ^ 2 * ∑ i, u i ^ 2)
    0 < M.trace.re ∧ M.trace.re⁻¹ ≤ v ∧ σ.PosSemidef ∧ σ.trace = 1 ∧
      ‖σ‖ ^ 2 ≤ v ^ 2 * ‖S‖ ^ 2 := by
  intro M σ v
  obtain ⟨hb, hv⟩ := cbCurve_inverse_trace hu ha hS hs
  have hM : M.PosSemidef := checkerboardWhitenedInput_posSemidef _ _ hS
  have he : (M.trace.re : ℂ) = M.trace :=
    Complex.ext rfl ((Complex.ofReal_im _).trans (Complex.nonneg_iff.mp hM.trace_nonneg).2)
  have hb' : 0 < M.trace.re := hb
  refine ⟨hb', hv, hM.smul (inv_pos.mpr hb').le, ?_, ?_⟩
  · rw [show σ = M.trace.re⁻¹ • M from rfl, Matrix.trace_smul,
      Complex.real_smul, Complex.ofReal_inv, he]
    exact inv_mul_cancel₀ (fun h ↦ hb'.ne' (by rw [h]; rfl))
  · have hl : ‖M‖ ^ 2 ≤ ‖S‖ ^ 2 := sub_nonneg.mp (cbCurve_loss_nonneg hu ha S)
    unfold σ cbCurveNormalized
    rw [norm_smul_of_nonneg (inv_pos.mpr hb').le, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hb').le hv 2) hl (sq_nonneg _) (sq_nonneg _)

end PEPSProofs.ReadoutBorn
