import PEPSProofs.CheckerboardMixedScalar

/-! Extend a row observable by zero to every unselected physical block in fd:eq:checker6AB.
The factor p compensates for the normalization on the merged rows. -/

open Matrix MeasureTheory Finset QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open CheckerboardStar
open FrontierTracelessBasis (Direction numberedObservable)


variable {I : Type*} [Fintype I] {k : ℕ}

def cbMixedPad {p : ℕ} (s : Fin p) (H : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (p * k)) (Fin (p * k)) ℂ :=
  Matrix.of fun i j ↦
    let a : Fin p × Fin k := finProdFinEquiv.symm i
    let b : Fin p × Fin k := finProdFinEquiv.symm j
    if a.1 = s ∧ b.1 = s then (p : ℂ) * H a.2 b.2 else 0

theorem cbMixed_pad_apply {p : ℕ} (s i j : Fin p) (r t : Fin k) (H : Matrix (Fin k) (Fin k) ℂ) :
    cbMixedPad s H (finProdFinEquiv (i, r)) (finProdFinEquiv (j, t)) =
      if i = s ∧ j = s then (p : ℂ) * H r t else 0 := by
  simp only [cbMixedPad, Matrix.of_apply, Equiv.symm_apply_apply]

theorem cbMixed_pad_trace {p : ℕ} (s : Fin p) {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.trace = 0) :
    (cbMixedPad s H).trace = 0 := by
  rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, cbMixed_pad_apply, and_self]
  rw [sum_eq_single_of_mem s (mem_univ s)]
  · have hh : ∑ i, H i i = 0 := hH
    simp [← mul_sum, hh]
  intro i _ hi
  simp [hi]

theorem cbMixed_pad_norm {p : ℕ} (s : Fin p) (H : Matrix (Fin k) (Fin k) ℂ) :
    ‖cbMixedPad s H‖ ^ 2 = (p : ℝ) ^ 2 * ‖H‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum, Matrix.frobenius_norm_sq_eq_sum,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single_of_mem s (mem_univ s)]
  · rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single_of_mem s (mem_univ s)]
    · simp [cbMixed_pad_apply, mul_pow, mul_sum]
    intro j _ hj
    simp [cbMixed_pad_apply, hj]
  intro i _ hi
  refine sum_eq_zero fun r _ ↦ ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [cbMixed_pad_apply, hi]

theorem cbMixed_pad_pair {p : ℕ} (s : Fin p) (H : Matrix (Fin k) (Fin k) ℂ) (B : Matrix I I ℂ)
    (g : Sample (Fin p × (Fin k × I))) :
    (deletionRowOutput B (reindexSample (cbMixedMerge k I p) g) * cbMixedPad s H).trace =
      (deletionRowOutput B (closedRowBlock s g) * H).trace := by
  rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single_of_mem s (mem_univ s)]
  · rw [Matrix.trace]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      sum_eq_single_of_mem s (mem_univ s)]
    · rw [Matrix.diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [cbMixed_pad_apply, ite_eq_left ⟨rfl, rfl⟩, cbMixed_block_entry]
      have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.neZero s).out
      field_simp
    intro j _ hj
    simp [cbMixed_pad_apply, hj]
  intro j _ hj
  refine sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [cbMixed_pad_apply, hj]

def cbMixedRowScore (H : Matrix (Fin k) (Fin k) ℂ) (B : Matrix I I ℂ)
    (g : Sample (Fin k × I)) (d : ℝ) :=
  Complex.normSq ((deletionRowOutput B g * H).trace / (d : ℂ))

theorem cbMixed_row_same [DecidableEq I] (hk : 2 < k) {H : Matrix (Fin k) (Fin k) ℂ}
    (hH : H.trace = 0) (B : Matrix I I ℂ) {T : Matrix I I ℂ} (hT : T.PosSemidef)
    (ht : T.trace = 1) :
    let f := fun g ↦ cbMixedRowScore H B g (gaussianProbeTrace T g)
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      (inverseSecond k : ℝ) * (‖H‖ ^ 2 / (k : ℝ) ^ 2) * ‖B‖ ^ 2 := by
  intro f
  have h := deletion_row_density_integral hk H hH B Tᵀ hT.transpose ((Matrix.trace_transpose _).trans ht)
  dsimp only at h
  rw [Matrix.transpose_transpose] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  have he : (∑ r : Fin k × Fin k, Complex.normSq (H r.2 r.1)) = ‖H‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
    rw [sum_comm]
  have hb : (∑ r : I × I, Complex.normSq (B r.1 r.2)) = ‖B‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq, Matrix.frobenius_norm_sq_eq_sum]
  rw [he, hb, inverseSecond, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
    Nat.cast_one, Nat.cast_ofNat]
  have hn : (2 : ℝ) < k := by exact_mod_cast hk
  field_simp

theorem cbMixed_row_blocks {p : ℕ} [DecidableEq I] (hk : 2 < k) (s : Fin p) {H : Matrix (Fin k) (Fin k) ℂ}
    (hH : H.trace = 0) (B : Matrix I I ℂ) {T : Matrix I I ℂ} (hT : T.PosSemidef)
    (ht : T.trace = 1) :
    let μ := law (Fin p × (Fin k × I))
    let f := fun g ↦ cbMixedRowScore H B (closedRowBlock s g) (closedTracedProbe T g)
    Integrable f μ ∧ (∫ g, f g ∂μ) ≤
      (inverseSecond (p * k) : ℝ) * (‖H‖ ^ 2 / (k : ℝ) ^ 2) * ‖B‖ ^ 2 := by
  intro μ f
  have hp := cbCurve_pull_mean (reindexSample_measurePreserving (cbMixedMerge k I p))
    (f := fun g ↦ cbMixedRowScore (cbMixedPad s H) B g (gaussianProbeTrace T g))
    (cbMixed_row_same (hk.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Fin.neZero s).out))) (cbMixed_pad_trace s hH) B hT ht)
  simp only [cbMixedRowScore, cbMixed_pad_pair, cbMixed_pad_norm] at hp
  refine ⟨hp.1, hp.2.trans_eq ?_⟩
  have hn : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.neZero s).out
  rw [Nat.cast_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hn)]

theorem cbMixed_matrix_factor {m : Bool} {o t a : ℕ} (ho : 0 < o) (ha : a = cbCurveBath m t) :
    cbMixedMatrixFactor m o t =
      (35 : ℝ) ^ o * ((a : ℝ) / ((a * 6 ^ o : ℕ) : ℝ) ^ 2) := by
  subst a
  obtain ⟨hk, he⟩ := cbCurve_row_size m ho t
  have hn : 1 ≤ rows m o t ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hr : (4 : ℝ) < rows m o t := by exact_mod_cast hk.trans_eq he
  have hpos : 0 < (rows m o t : ℝ) ^ 2 - 1 := by nlinarith
  rw [cbMixedMatrixFactor, haar, ite_eq_right ho.ne', he]
  push_cast [Nat.cast_sub hn]
  unfold cbCurveBath
  push_cast
  field_simp

theorem cbMixed_matrix_factor_le {m : Bool} {o t a : ℕ}
    (ho : 0 < o) (ha : cbCurveBath m t ≤ a) :
    (35 : ℝ) ^ o * ((a : ℝ) / ((a * 6 ^ o : ℕ) : ℝ) ^ 2) ≤ cbMixedMatrixFactor m o t := by
  have h : 0 < cbCurveBath m t := by cases m <;> simp [cbCurveBath, physicalRows]
  have h' : 0 < a := h.trans_le ha
  have he (b : ℕ) (hb : 0 < b) :
      (b : ℝ) / ((b * 6 ^ o : ℕ) : ℝ) ^ 2 = 1 / b / ((6 : ℝ) ^ o) ^ 2 := by
    push_cast
    field_simp
  rw [cbMixed_matrix_factor ho rfl, he a h', he _ h]
  gcongr

theorem cbMixed_sum_price {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    {m : Bool} {o t a : ℕ} (ho : 0 < o) (ha : cbCurveBath m t ≤ a)
    {j k : ℕ} (hk : 2 < k) (hj : k ≤ j)
    (B : S → Matrix I I ℂ)
    (f : ((Fin o → Direction 6) × S) → Ω → ℝ)
    (hf : ∀ q, Integrable (f q) μ ∧
      (∫ z, f q z ∂μ) ≤ (inverseSecond j : ℝ) *
        (‖FrontierHaar.bathLift a (numberedObservable q.1)‖ ^ 2 /
          ((a * 6 ^ o : ℕ) : ℝ) ^ 2) * ‖B q.2‖ ^ 2) :
    Integrable (fun z ↦ ∑ q, f q z) μ ∧
      (∫ z, ∑ q, f q z ∂μ) ≤ cbMixedMatrixFactor m o t * inverseSecond k * ∑ u, ‖B u‖ ^ 2 := by
  refine ⟨integrable_finsetSum _ (fun q _ ↦ (hf q).1), ?_⟩
  rw [integral_finsetSum _ (fun q _ ↦ (hf q).1)]
  have hfac := cbMixed_matrix_factor_le ho ha
  have hbound := mul_le_mul hfac (cbMixed_inverse_le hk hj)
    (by unfold inverseSecond; positivity) (cbMixed_matrix_nonneg m o t)
  refine (sum_le_sum fun q _ ↦ (hf q).2).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right hbound (sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [Fintype.sum_prod_type]
  simp only [FrontierHaar.bathLift_frobenius_sq, FrontierTracelessBasis.numberedObservable_frobenius_sq,
    mul_one, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, FrontierTracelessBasis.card_product_directions]
  norm_num
  ring

end PEPSProofs.ReadoutBorn
