import PEPSProofs.CheckerboardSpectatorBound
import QICLean.Analysis.TraceDistance
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The four-thirds bound in the mixed term of normalized low-corner deletion. -/

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius

noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I]

private def flipCopies (I : Type*) [DecidableEq I] : Matrix (I × I) (I × I) ℂ :=
  Equiv.Perm.permMatrix ℂ (Equiv.prodComm I I)

private theorem flipCopies_trace (A B : Matrix I I ℂ) :
    (flipCopies I * (A ⊗ₖ B)).trace = (A * B).trace := by
  rw [flipCopies, PEquiv.toMatrix_toPEquiv_mul]
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply,
    Equiv.prodComm_apply, Matrix.kroneckerMap_apply, id_eq]
  exact Finset.sum_comm

private theorem flipCopies_trace_le (T : Matrix (I × I) (I × I) ℂ) (hT : T.PosSemidef) :
    (flipCopies I * T).trace.re ≤ T.trace.re := by
  let P := flipCopies I
  have hP : Pᴴ = P := by
    rw [show P = flipCopies I from rfl, flipCopies, conjTranspose_permMatrix]
    rfl
  have hPP : Pᴴ * P = 1 := by
    rw [show P = flipCopies I from rfl, flipCopies, conjTranspose_permMatrix,
      ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  have h := (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_conjTranspose_mul_self (1 - P)).trace_mul_nonneg hT)).1
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, hPP, hP, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re,
    Complex.sub_re] at h
  change (P * T).trace.re ≤ T.trace.re
  linarith

/-- The two-copy swap contraction gives the sharp estimate for a joint density,
including singular densities and an arbitrary finite spectator space. -/
theorem density_anticommutator_bound (J H : Matrix I I ℂ)
    (hJ : J.PosSemidef) (htr : J.trace = 1) (hH : H.IsHermitian) :
    frobeniusNormSq (H * J + J * H) ≤
      2 * (J * (H * H)).trace.re + 2 * (J * H).trace.re ^ 2 := by
  let K := H ⊗ₖ (1 : Matrix I I ℂ) + (1 : Matrix I I ℂ) ⊗ₖ H
  let T := K * (J ⊗ₖ J) * Kᴴ
  have hT : T.PosSemidef := (hJ.kronecker hJ).mul_mul_conjTranspose_same K
  have hexpand : T =
      (H * J * H) ⊗ₖ J + (J * H) ⊗ₖ (H * J) +
      ((H * J) ⊗ₖ (J * H) + J ⊗ₖ (H * J * H)) := by
    simp only [T, K, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one, hH.eq,
      Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hswap : (flipCopies I * T).trace.re = frobeniusNormSq (H * J + J * H) := by
    rw [frobeniusNormSq, ← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hexpand]
    simp only [conjTranspose_add, conjTranspose_mul, hH.eq, hJ.isHermitian.eq, Matrix.mul_add,
      Matrix.add_mul, Matrix.trace_add, flipCopies_trace, Matrix.mul_assoc]
    apply congrArg Complex.re
    ac_rfl
  have h := flipCopies_trace_le T hT
  rw [hswap, hexpand] at h
  simp only [Matrix.trace_add, Matrix.trace_kronecker, htr, mul_one, one_mul,
    Matrix.mul_assoc, trace_mul_comm H (J * H), trace_mul_comm H J, Complex.add_re,
    Complex.mul_re] at h
  nlinarith [sq_nonneg (J * H).trace.im]

omit [DecidableEq I] in
/-- Retain the diagonal of the nonnegative double sum of
`p i * p j * (d i + d j)^2`. -/
private theorem diagonal_variance (p d : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    2 * ∑ i, p i * (p i * d i ^ 2) ≤
      (∑ i, p i * d i ^ 2) + (∑ i, p i * d i) ^ 2 := by
  let m := ∑ i, p i * d i
  let v := ∑ i, p i * d i ^ 2
  have hpoint (i : I) : 4 * (p i * d i ^ 2) ≤ d i ^ 2 + 2 * d i * m + v := by
    calc
      _ = p i * (d i + d i) ^ 2 := by ring
      _ ≤ ∑ j, p j * (d i + d j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ p j * (d i + d j) ^ 2)
          (fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _)) (Finset.mem_univ i)
      _ = ∑ j, (d i ^ 2 * p j + 2 * d i * (p j * d j) + p j * d j ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hp₁, mul_one]
  have h : 4 * (∑ i, p i * (p i * d i ^ 2)) ≤ v + (2 * m) * m + v * 1 := by
    calc
      _ ≤ ∑ i, (p i * d i ^ 2 + 2 * m * (p i * d i) + v * p i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hp i)]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hp₁]
  change _ ≤ v + m ^ 2
  linarith

omit [DecidableEq I] in
/-- The deficit in the whitened square controls `q²`, where `q = t m'(t)`
on the radial path. -/
private theorem centered_diagonal_bound (p c d : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1) :
    let m := ∑ i, p i * d i
    let q := ∑ i, p i * (c i * (d i - m))
    let x := fun i ↦ c i * (d i - m) - (m + q) / 2
    2 * (∑ i, p i * x i ^ 2) + 2 * (∑ i, p i * x i) ^ 2 ≤
      2 * (∑ i, p i * d i ^ 2) - 2 / 3 * m ^ 2 := by
  intro m q x
  let f (i : I) := c i * (d i - m)
  let r := (m + q) / 2
  have hmean : (∑ i, p i * x i) = q - r := by
    change (∑ i, p i * (f i - r)) = q - r
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁, one_mul]
    rfl
  have hpoint (i : I) :
      x i ^ 2 ≤ d i ^ 2 + (2 * q - 2 * m) * d i + (-2 * q - 2 * r) * f i +
        (m ^ 2 - 2 * q * m + q ^ 2 + r ^ 2) := by
    change (f i - r) ^ 2 ≤ _
    have hdef : f i ^ 2 + (d i - m - f i) ^ 2 ≤ (d i - m) ^ 2 := by
      dsimp only [f]
      linarith only [mul_nonneg (mul_nonneg (hc₀ i) (sub_nonneg.mpr (hc₁ i)))
        (sq_nonneg (d i - m))]
    linarith only [hdef, sq_nonneg (d i - m - f i + q)]
  have hsum : (∑ i, p i * x i ^ 2) ≤
      (∑ i, p i * d i ^ 2) + (2 * q - 2 * m) * m + (-2 * q - 2 * r) * q +
        (m ^ 2 - 2 * q * m + q ^ 2 + r ^ 2) := by
    calc
      _ ≤ ∑ i, (p i * d i ^ 2 + (2 * q - 2 * m) * (p i * d i) +
          (-2 * q - 2 * r) * (p i * f i) + (m ^ 2 - 2 * q * m + q ^ 2 + r ^ 2) * p i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hp i)]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp₁, mul_one]
  rw [hmean]
  dsimp only [r] at hsum ⊢
  linarith only [hsum, sq_nonneg (m + 3 * q)]

omit [DecidableEq I] in
private theorem mixed_diagonal_bound (p c d : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1) :
    let m := ∑ i, p i * d i
    let q := ∑ i, p i * (c i * (d i - m))
    let x := fun i ↦ c i * (d i - m) - (m + q) / 2
    2 * (∑ i, p i * x i ^ 2) + 2 * (∑ i, p i * x i) ^ 2 ≤ 4 / 3 * ∑ i, d i ^ 2 := by
  intro m q x
  refine (centered_diagonal_bound p c d hp hp₁ hc₀ hc₁).trans ?_
  have h : 2 * (∑ i, p i * d i ^ 2) - (∑ i, p i * (p i * d i ^ 2)) ≤ ∑ i, d i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by linarith only [sq_nonneg ((1 - p i) * d i)]
  linarith only [h, diagonal_variance p d hp hp₁]

private def offEnergy (A : Matrix I I ℂ) (i j : I) : ℝ :=
  if i = j then 0 else Complex.normSq (A i j)

private theorem weighted_offEnergy_le (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    2 * (∑ i, p i * ∑ j, offEnergy A i j) ≤ ∑ i, ∑ j, offEnergy A i j := by
  have hsymm (i j : I) : offEnergy A j i = offEnergy A i j := by
    by_cases h : i = j
    · rw [h]
    simp only [offEnergy, ite_eq_right h, ite_eq_right (Ne.symm h), ← hA.apply i j,
      Complex.star_def, Complex.normSq_conj]
  have hsum : (∑ i, ∑ j, p j * offEnergy A i j) = ∑ i, p i * ∑ j, offEnergy A i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j]
  rw [two_mul]
  calc
    _ = ∑ i, ∑ j, (p i + p j) * offEnergy A i j := by
      conv_lhs => rhs; rw [← hsum]
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases h : i = j
      · simp [offEnergy, h]
      have hij : p i + p j ≤ 1 := by
        rw [← hp₁, ← Finset.sum_pair h]
        exact Finset.sum_le_univ_sum_of_nonneg fun l ↦ hp l
      rw [offEnergy, ite_eq_right h]
      exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hij

private theorem square_diagonal (A : Matrix I I ℂ) (hA : A.IsHermitian) (i : I) :
    ((A * A) i i).re = (A i i).re ^ 2 + ∑ j, offEnergy A i j := by
  have hr : ((A i i).re : ℂ) = A i i := Complex.conj_eq_iff_re.mp (hA.apply i i)
  calc
    _ = ∑ j, ((if i = j then (A i i).re ^ 2 else 0) + offEnergy A i j) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i = j
      · subst j
        simp only [offEnergy, ↓reduceIte, add_zero]
        conv_lhs => rw [← hr]
        simp [pow_two]
      simp only [offEnergy, ite_eq_right h, zero_add, ← hA.apply j i, Complex.star_def,
        Complex.mul_conj, Complex.ofReal_re]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The mean of the diagonal of the perturbation under a tilted marginal. -/
def mixedMean (p d : I → ℝ) := ∑ i, p i * d i

/-- The derivative of the mean with respect to log radius, `q = t m'(t)`. -/
def mixedSlope (p c d : I → ℝ) := ∑ i, p i * (c i * (d i - mixedMean p d))

/-- The centered insertion after integration by parts in the common eigenbasis
of the marginal and the covariance. -/
def mixedN (p c : I → ℝ) (E : Matrix I I ℂ) : Matrix I I ℂ :=
  let d (i : I) := (E i i).re
  let m := mixedMean p d
  let q := mixedSlope p c d
  checkerboardWhitenedInput c E - (m : ℂ) • diagonal (fun i ↦ (c i : ℂ)) -
    (((m + q) / 2 : ℝ) : ℂ) • 1

theorem mixedN_hermitian (p c : I → ℝ) (E : Matrix I I ℂ) (hE : E.IsHermitian) :
    (mixedN p c E).IsHermitian := by
  have hd (v : I → ℝ) : (diagonal (fun i ↦ (v i : ℂ))).IsHermitian := by
    exact Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by simp [IsSelfAdjoint]
  have hs (x : ℝ) : IsSelfAdjoint (x : ℂ) := by simp [IsSelfAdjoint]
  refine ((show (checkerboardWhitenedInput c E).IsHermitian from ?_).sub
    ((hd c).smul (hs _))).sub (Matrix.isHermitian_one.smul (hs _))
  unfold checkerboardWhitenedInput Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, (hd (fun i ↦ Real.sqrt (c i))).eq,
    hE.eq, Matrix.mul_assoc]

theorem mixedN_diag (p c : I → ℝ) (E : Matrix I I ℂ) (hc₀ : ∀ i, 0 ≤ c i) (i : I) :
    let d (j : I) := (E j j).re
    let m := mixedMean p d
    let q := mixedSlope p c d
    (mixedN p c E i i).re = c i * (d i - m) - (m + q) / 2 := by
  intro d m q
  simp only [mixedN, checkerboardWhitenedInput, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
    mul_one, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  change Real.sqrt (c i) * (E i i).re * Real.sqrt (c i) - m * c i - (m + q) / 2 = _
  rw [mul_right_comm, Real.mul_self_sqrt (hc₀ i)]
  dsimp only [d]
  ring

private theorem mixedN_off_diag (p c : I → ℝ) (E : Matrix I I ℂ)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1) (i j : I) :
    offEnergy (mixedN p c E) i j ≤ offEnergy E i j := by
  by_cases h : i = j
  · simp [offEnergy, h]
  simp only [offEnergy, ite_eq_right h, mixedN, checkerboardWhitenedInput, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, smul_zero, sub_zero,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt (hc₀ i), Real.mul_self_sqrt (hc₀ j)]
  exact (mul_le_of_le_one_right (mul_nonneg (hc₀ i) (Complex.normSq_nonneg _)) (hc₁ j)).trans
    (mul_le_of_le_one_left (Complex.normSq_nonneg _) (hc₁ i))

theorem mixedN_trace_bound (p c : I → ℝ) (E : Matrix I I ℂ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    (hE : E.IsHermitian) :
    let N := mixedN p c E
    let τ := diagonal (fun i ↦ (p i : ℂ))
    2 * (τ * (N * N)).trace.re + 2 * (τ * N).trace.re ^ 2 ≤ 4 / 3 * frobeniusNormSq E := by
  intro N τ
  have hN : N.IsHermitian := mixedN_hermitian p c E hE
  have ht (A : Matrix I I ℂ) : (τ * A).trace.re = ∑ i, p i * (A i i).re := by
    simp only [τ, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
      Complex.re_ofReal_mul]
  have hnorm : frobeniusNormSq E = (∑ i, (E i i).re ^ 2) + ∑ i, ∑ j, offEnergy E i j := by
    rw [frobeniusNormSq, ← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hE.eq]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, square_diagonal E hE,
      Finset.sum_add_distrib]
  have hd : 2 * (∑ i, p i * (N i i).re ^ 2) + 2 * (∑ i, p i * (N i i).re) ^ 2 ≤
      4 / 3 * ∑ i, (E i i).re ^ 2 := by
    simp only [N, mixedN_diag p c E hc₀]
    exact mixed_diagonal_bound p c (fun i ↦ (E i i).re) hp hp₁ hc₀ hc₁
  have ho : 2 * (∑ i, p i * ∑ j, offEnergy N i j) ≤ 4 / 3 * ∑ i, ∑ j, offEnergy E i j := by
    refine (weighted_offEnergy_le p hp hp₁ N hN).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ (mixedN_off_diag p c E hc₀ hc₁ i j).trans ?_
    refine le_mul_of_one_le_left ?_ (by norm_num)
    unfold offEnergy
    split <;> simp [Complex.normSq_nonneg]
  rw [ht, ht, hnorm]
  simp only [square_diagonal N hN, mul_add, Finset.sum_add_distrib]
  linarith only [hd, ho]

/-- The low-corner mixed term has squared norm at most four thirds of the
perturbation energy before averaging over spectator probes. -/
theorem mixedN_anticommutator_bound {R : Type*} [Fintype R] [DecidableEq R]
    (p c : I → ℝ) (E : Matrix I I ℂ) (J : Matrix (I × R) (I × R) ℂ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    (hE : E.IsHermitian) (hJ : J.PosSemidef)
    (hmarg : partialTraceRight J = diagonal (fun i ↦ (p i : ℂ))) :
    let H := mixedN p c E ⊗ₖ (1 : Matrix R R ℂ)
    frobeniusNormSq (H * J + J * H) ≤ 4 / 3 * frobeniusNormSq E := by
  intro H
  have htr : J.trace = 1 := by
    rw [← Matrix.trace_partialTraceRight, hmarg, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      hp₁, Complex.ofReal_one]
  have hH : H.IsHermitian := by
    unfold H Matrix.IsHermitian
    rw [conjTranspose_kronecker, conjTranspose_one, (mixedN_hermitian p c E hE).eq]
  refine (density_anticommutator_bound J H hJ htr hH).trans ?_
  unfold H
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.trace_partialTraceRight_mul,
    ← Matrix.trace_partialTraceRight_mul, hmarg]
  exact mixedN_trace_bound p c E hp hp₁ hc₀ hc₁ hE

end PEPSProofs.LowCorner
