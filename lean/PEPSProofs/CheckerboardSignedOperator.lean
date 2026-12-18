import PEPSProofs.CheckerboardRaySpectrum
import PEPSProofs.CheckerboardSignedWick
import QICLean.Analysis.WeightedRectangular

/-! Hilbert--Schmidt bounds for the anticommutator in the checkerboard
signed Wick term. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace PEPSProofs.ReadoutBorn

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- In the signed coefficient the two possible orders have the same weight. -/
def checkerboardTraceAnticommutator (H B : Matrix I I ℂ) : Matrix I I ℂ :=
  (1 / 2 : ℂ) • (H * B + B * H)

omit [DecidableEq I] in
private theorem checkerboard_frobenius_nonneg (A : Matrix I I ℂ) :
    0 ≤ frobeniusNormSq A := by
  unfold frobeniusNormSq
  positivity

omit [DecidableEq I] in
private theorem checkerboard_frobenius_eq_sum (A : Matrix I I ℂ) :
    frobeniusNormSq A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  unfold frobeniusNormSq
  rw [← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private theorem checkerboard_diagonal_anticommutator (ev : I → ℝ) (B : Matrix I I ℂ)
    (R : ℝ) (hev : ∀ i, |ev i| ≤ R) :
    frobeniusNormSq (checkerboardTraceAnticommutator (diagonal fun i ↦ (ev i : ℂ)) B) ≤
      R ^ 2 * frobeniusNormSq B := by
  rw [checkerboard_frobenius_eq_sum, checkerboard_frobenius_eq_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hEntry :
      checkerboardTraceAnticommutator (diagonal fun a ↦ (ev a : ℂ)) B i j =
        (((ev i + ev j) / 2 : ℝ) : ℂ) * B i j := by
    simp only [checkerboardTraceAnticommutator, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_ofNat]
    ring
  have hMean : |(ev i + ev j) / 2| ≤ R := by
    have h := (abs_add_le (ev i) (ev j)).trans (add_le_add (hev i) (hev j))
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    linarith
  have hSq : ((ev i + ev j) / 2) ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hMean 2
  rw [hEntry, Complex.normSq_mul, Complex.normSq_ofReal]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_two] using hSq) (Complex.normSq_nonneg _)

/-- The Frobenius norm of the anticommutator is bounded by the largest
absolute eigenvalue of its Hermitian coefficient times the input norm. -/
theorem checkerboardTraceAnticommutator_frobenius_le (H B : Matrix I I ℂ)
    (hH : H.IsHermitian) (R : ℝ) (hev : ∀ i, |hH.eigenvalues i| ≤ R) :
    frobeniusNormSq (checkerboardTraceAnticommutator H B) ≤ R ^ 2 * frobeniusNormSq B := by
  let U : Matrix I I ℂ := hH.eigenvectorUnitary
  let diagH := diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
  let X := star U * B * U
  have hU : U ∈ Matrix.unitaryGroup I ℂ := hH.eigenvectorUnitary.prop
  have hUstar : star U ∈ Matrix.unitaryGroup I ℂ := Unitary.star_mem hU
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hHmat : H = U * diagH * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hleft : star U * H = diagH * star U := by
    calc
      _ = (star U * U) * diagH * star U := by rw [hHmat]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.one_mul]
  have hright : H * U = U * diagH := by
    rw [hHmat, Matrix.mul_assoc (U * diagH) (star U) U, hUU, Matrix.mul_one]
  have hTerm₁ : star U * (H * B) * U = diagH * X := by
    rw [← Matrix.mul_assoc (star U) H B, hleft]
    simp only [X, Matrix.mul_assoc]
  have hTerm₂ : star U * (B * H) * U = X * diagH := by
    simp only [X, Matrix.mul_assoc, hright]
  have hConj : star U * checkerboardTraceAnticommutator H B * U =
      checkerboardTraceAnticommutator diagH X := by
    simp only [checkerboardTraceAnticommutator, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, hTerm₁, hTerm₂]
  have hF (A : Matrix I I ℂ) : frobeniusNormSq (star U * A * U) = frobeniusNormSq A := by
    rw [frobeniusNormSq_mul_unitary _ U hU, frobeniusNormSq_unitary_mul _ A hUstar]
  rw [← hF (checkerboardTraceAnticommutator H B), hConj, ← hF B]
  exact checkerboard_diagonal_anticommutator _ X R hev

open scoped Matrix.Norms.L2Operator in
/-- The same estimate in the matrix operator norm of the Hermitian coefficient. -/
theorem checkerboardTraceAnticommutator_frobenius_le_opNorm [Nonempty I] (H B : Matrix I I ℂ)
    (hH : H.IsHermitian) :
    frobeniusNormSq (checkerboardTraceAnticommutator H B) ≤ ‖H‖ ^ 2 * frobeniusNormSq B := by
  apply checkerboardTraceAnticommutator_frobenius_le H B hH _
  intro i
  exact spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real i)

/-- A finite family of signed Wick pairings obeys the summed Hilbert--Schmidt
bound with the same spectral bound for every spectator coordinate. -/
theorem checkerboardTraceAnticommutator_sum_bound {J : Type*} [Fintype J]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (A B : J → Matrix I I ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hev : ∀ i, |hH.eigenvalues i| ≤ R) :
    ‖∑ j, (A j * checkerboardTraceAnticommutator H (B j)).trace‖ ≤
      R * (Real.sqrt (∑ j, frobeniusNormSq (A j)) * Real.sqrt (∑ j, frobeniusNormSq (B j))) := by
  let a (j : J) := Real.sqrt (frobeniusNormSq (A j))
  let b (j : J) := Real.sqrt (frobeniusNormSq (B j))
  have hs (j : J) :
      ‖(A j * checkerboardTraceAnticommutator H (B j)).trace‖ ≤ R * (a j * b j) := by
    have h := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq
      (A j)ᴴ (checkerboardTraceAnticommutator H (B j))
    have hAdj : frobeniusNormSq (A j)ᴴ = frobeniusNormSq (A j) := by
      unfold frobeniusNormSq
      rw [frobenius_norm_conjTranspose]
    rw [conjTranspose_conjTranspose, hAdj] at h
    have hSq := h.trans (mul_le_mul_of_nonneg_left
      (checkerboardTraceAnticommutator_frobenius_le H (B j) hH R hev)
      (checkerboard_frobenius_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).mp
    calc
      _ ≤ frobeniusNormSq (A j) * (R ^ 2 * frobeniusNormSq (B j)) := hSq
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (checkerboard_frobenius_nonneg _),
          Real.sq_sqrt (checkerboard_frobenius_nonneg _)]
        ring
  have hcs : (∑ j, a j * b j) ≤
      Real.sqrt (∑ j, frobeniusNormSq (A j)) * Real.sqrt (∑ j, frobeniusNormSq (B j)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simp only [a, b, Real.sq_sqrt (checkerboard_frobenius_nonneg _)] at h
    apply (sq_le_sq₀ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ checkerboard_frobenius_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ checkerboard_frobenius_nonneg _)]
  calc
    _ ≤ ∑ j, ‖(A j * checkerboardTraceAnticommutator H (B j)).trace‖ := norm_sum_le _ _
    _ ≤ ∑ j, R * (a j * b j) := Finset.sum_le_sum fun j _ ↦ hs j
    _ = R * ∑ j, a j * b j := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hR

/-- In the covariance eigenbasis, multiply by the square root covariance
on each side of an input coefficient. -/
def checkerboardWhitenedInput (c : I → ℝ) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonal (fun i ↦ (Real.sqrt (c i) : ℂ)) * A * diagonal (fun i ↦ (Real.sqrt (c i) : ℂ))

/-- The Hermitian coefficient of the signed anticommutator. -/
def checkerboardSignedTraceOperator (q : ℝ) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  A.trace • 1 + (q : ℂ) • A

/-- This trace operator represents the coefficient in the cubic Wick formula. -/
theorem checkerboardTraceAnticommutator_signedOperator (q : ℝ) (A B : Matrix I I ℂ) :
    checkerboardTraceAnticommutator (checkerboardSignedTraceOperator (2 * q) A) B =
      A.trace • B + (q : ℂ) • (A * B + B * A) := by
  ext i j
  simp only [checkerboardTraceAnticommutator, checkerboardSignedTraceOperator, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem checkerboard_whitened_hermitian (c : I → ℝ) (A : Matrix I I ℂ)
    (hA : A.IsHermitian) : (checkerboardWhitenedInput c A).IsHermitian := by
  let C := diagonal (fun i ↦ (Real.sqrt (c i) : ℂ))
  have hC : Cᴴ = C := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C, Matrix.conjTranspose_apply]
    · simp [C, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  change (C * A * C)ᴴ = C * A * C
  rw [conjTranspose_mul, conjTranspose_mul, hC, hA.eq, Matrix.mul_assoc]

theorem checkerboardSignedTraceOperator_hermitian (q : ℝ) (A : Matrix I I ℂ)
    (hA : A.IsHermitian) : (checkerboardSignedTraceOperator q A).IsHermitian := by
  have htr : IsSelfAdjoint A.trace := by
    change star A.trace = A.trace
    rw [← Matrix.trace_conjTranspose, hA.eq]
  have hq : IsSelfAdjoint (q : ℂ) := by
    change star (q : ℂ) = q
    simp
  exact (Matrix.isHermitian_one.smul htr).add (hA.smul hq)

private theorem checkerboard_whitened_frobenius_le (c : I → ℝ) (A : Matrix I I ℂ)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1) :
    frobeniusNormSq (checkerboardWhitenedInput c A) ≤ frobeniusNormSq A := by
  simp only [checkerboard_frobenius_eq_sum, checkerboardWhitenedInput, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hi : Real.sqrt (c i) * Real.sqrt (c i) ≤ 1 := by rw [Real.mul_self_sqrt (hc₀ i)]; exact hc₁ i
  have hj : Real.sqrt (c j) * Real.sqrt (c j) ≤ 1 := by rw [Real.mul_self_sqrt (hc₀ j)]; exact hc₁ j
  exact (mul_le_of_le_one_right (mul_nonneg (mul_self_nonneg _) (Complex.normSq_nonneg _)) hj).trans
    (mul_le_of_le_one_left (Complex.normSq_nonneg _) hi)

omit [DecidableEq I] in
private theorem checkerboard_star_dot_self {u : I → ℂ}
    (hu : (∑ i, Complex.normSq (u i)) = 1) : star u ⬝ᵥ u = 1 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  exact_mod_cast hu

private theorem checkerboard_trace_rankOne (c : I → ℝ) (Δ : Matrix I I ℂ) (u : I → ℂ) :
    let v (i : I) := (Real.sqrt (c i) : ℂ) * u i
    (Δ * Matrix.vecMulVec v (star v)).trace =
      star u ⬝ᵥ (checkerboardWhitenedInput c Δ *ᵥ u) := by
  intro v
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec, checkerboardWhitenedInput, diagonal_mul, mul_diagonal,
    Pi.star_apply, Complex.star_def, v, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem checkerboard_trace_covariance_deficit (c : I → ℝ) (Δ : Matrix I I ℂ)
    (hc : ∀ i, 0 ≤ c i) (hΔ : Δ.trace = 0) :
    (Δ * diagonal (fun i ↦ ((-(1 - c i) : ℝ) : ℂ))).trace =
      (checkerboardWhitenedInput c Δ).trace := by
  have h (i : I) : (Real.sqrt (c i) : ℂ) * (Real.sqrt (c i) : ℂ) = c i := by
    exact_mod_cast Real.mul_self_sqrt (hc i)
  have hsub :
      (Δ * diagonal (fun i ↦ ((-(1 - c i) : ℝ) : ℂ))).trace =
        (checkerboardWhitenedInput c Δ).trace - Δ.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, checkerboardWhitenedInput,
      Matrix.diagonal_mul, ← Finset.sum_sub_distrib, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (↑(Real.sqrt (c i)) : ℂ) (Δ i i), mul_assoc, h i]
    ring
  simpa only [hΔ, sub_zero] using hsub


private theorem checkerboard_signed_eigenvector_bound (c : I → ℝ) (Δ : Matrix I I ℂ)
    (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (u : I → ℂ) (hu : (∑ i, Complex.normSq (u i)) = 1)
    {ev : ℝ} (hev :
      checkerboardSignedTraceOperator q (checkerboardWhitenedInput c Δ) *ᵥ u = ev • u) :
    |ev| ≤ Real.sqrt ((∑ i, (1 - c i) ^ 2) + q ^ 2) * Real.sqrt (frobeniusNormSq Δ) := by
  let v (i : I) := (Real.sqrt (c i) : ℂ) * u i
  let T := diagonal (fun i ↦ ((-(1 - c i) : ℝ) : ℂ)) +
    (q : ℂ) • Matrix.vecMulVec v (star v)
  have huDot := checkerboard_star_dot_self hu
  have hv : (∑ i, Complex.normSq (v i)) ≤ 1 := by
    rw [← hu]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [v, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hc₀ i)]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (hc₁ i)
  have hT : frobeniusNormSq T ≤ (∑ i, (1 - c i) ^ 2) + q ^ 2 := by
    rw [checkerboard_frobenius_eq_sum]
    simpa only [T, Matrix.add_apply, Matrix.diagonal_apply, apply_ite Complex.ofReal,
      Complex.ofReal_zero, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def] using
      checkerboardRay_rankOne_signedNormSq_le (fun i ↦ 1 - c i) v
        (fun i ↦ sub_nonneg.mpr (hc₁ i)) hv hq
  have heval : (Δ * T).trace = (ev : ℂ) := by
    have h₁ : (Δ * T).trace = (checkerboardWhitenedInput c Δ).trace +
        (q : ℂ) * (star u ⬝ᵥ (checkerboardWhitenedInput c Δ *ᵥ u)) := by
      simp only [T, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        checkerboard_trace_covariance_deficit c Δ hc₀ htrace, checkerboard_trace_rankOne c Δ u, v]
    have h₂ : star u ⬝ᵥ (checkerboardSignedTraceOperator q (checkerboardWhitenedInput c Δ) *ᵥ u) =
        (checkerboardWhitenedInput c Δ).trace +
          (q : ℂ) * (star u ⬝ᵥ (checkerboardWhitenedInput c Δ *ᵥ u)) := by
      simp only [checkerboardSignedTraceOperator, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_smul, huDot, smul_eq_mul, mul_one]
    rw [h₁, ← h₂, hev, dotProduct_smul, huDot]
    simp [Complex.real_smul]
  have h := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq Δ T
  rw [hΔ.eq, heval, Complex.norm_real, Real.norm_eq_abs] at h
  have hprod := h.trans (mul_le_mul_of_nonneg_left hT (checkerboard_frobenius_nonneg _))
  have hsum : 0 ≤ (∑ i, (1 - c i) ^ 2) + q ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt (checkerboard_frobenius_nonneg _), mul_comm]
  exact hprod

/-- For a diagonal covariance in its eigenbasis, the trace-zero probe gives
the signed radical bound on every eigenvalue of the coefficient.
The scalar `S` bounds the sum of retained deficits with multiplicity `k`. -/
theorem checkerboardSignedTraceOperator_ray_spectral (c : I → ℝ) (Δ : Matrix I I ℂ)
    (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    {k : ℕ} (hk : 0 < k) (S : ℝ) (hS : (k : ℝ) * (∑ i : I, (1 - c i)) ≤ S) :
    let H := checkerboardSignedTraceOperator (2 / (k : ℝ)) (checkerboardWhitenedInput c Δ)
    ∀ hH : H.IsHermitian, ∀ i,
      |hH.eigenvalues i| ≤ Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ) := by
  intro H hH i
  let u := (hH.eigenvectorBasis i).ofLp
  have hu : (∑ j, Complex.normSq (u j)) = 1 := by
    simp only [u, Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq,
      OrthonormalBasis.norm_eq_one, one_pow]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq : 0 ≤ (2 / (k : ℝ)) := by positivity
  have h := checkerboard_signed_eigenvector_bound c Δ hΔ htrace hc₀ hc₁ hq u hu
    (hH.mulVec_eigenvectorBasis i)
  have hd (j : I) : 0 ≤ 1 - c j := sub_nonneg.mpr (hc₁ j)
  have hdSum : 0 ≤ ∑ j : I, (1 - c j) := Finset.sum_nonneg fun j _ ↦ hd j
  have hdS : (∑ j : I, (1 - c j)) ≤ S / (k : ℝ) :=
    (le_div_iff₀ hkR).mpr (by simpa only [mul_comm] using hS)
  have hSq : (∑ j : I, (1 - c j) ^ 2) ≤ (S / (k : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ j, (1 - c j) * ∑ r, (1 - c r) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ j)) (hd j)
      _ = (∑ j : I, (1 - c j)) ^ 2 := by rw [← Finset.sum_mul, pow_two]
      _ ≤ _ := pow_le_pow_left₀ hdSum hdS 2
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc
    _ ≤ Real.sqrt ((S / (k : ℝ)) ^ 2 + (2 / (k : ℝ)) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add hSq le_rfl)
    _ = _ := by
      rw [show (S / (k : ℝ)) ^ 2 + (2 / (k : ℝ)) ^ 2 = (S ^ 2 + 4) / (k : ℝ) ^ 2 by
        field_simp; ring, Real.sqrt_div (by positivity), Real.sqrt_sq hkR.le]

open scoped Matrix.Norms.L2Operator in
/-- The signed radical controls the actual operator norm of the bracket
coefficient at fixed covariance. -/
theorem checkerboardSignedTraceOperator_ray_opNorm [Nonempty I] (c : I → ℝ)
    (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    {k : ℕ} (hk : 0 < k) (S : ℝ) (hS : (k : ℝ) * (∑ i : I, (1 - c i)) ≤ S) :
    ‖checkerboardSignedTraceOperator (2 / (k : ℝ)) (checkerboardWhitenedInput c Δ)‖ ≤
      Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ) := by
  let H := checkerboardSignedTraceOperator (2 / (k : ℝ)) (checkerboardWhitenedInput c Δ)
  let R := Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hH : H.IsHermitian :=
    checkerboardSignedTraceOperator_hermitian _ _ (checkerboard_whitened_hermitian c Δ hΔ)
  have he := checkerboardSignedTraceOperator_ray_spectral c Δ hΔ htrace hc₀ hc₁ hk S hS hH
  let U : Matrix I I ℂ := hH.eigenvectorUnitary
  let E := diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
  have hU : U ∈ unitary (Matrix I I ℂ) := hH.eigenvectorUnitary.prop
  have hU1 : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hU
  have hHmat : H = U * E * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hE : ‖E‖ ≤ R := by
    rw [show E = diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) from rfl, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using he i
  change ‖H‖ ≤ R
  rw [hHmat]
  calc
    _ ≤ (‖U‖ * ‖E‖) * ‖star U‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖E‖ := by rw [norm_star, hU1, one_mul, mul_one]
    _ ≤ R := hE

/-- The signed Wick sum at one covariance is bounded by the radical from
the retained spectrum and the two Hilbert--Schmidt coordinate norms.
The first input's whitening can only decrease its Frobenius norm. -/
theorem checkerboardSignedWick_ray_sum_bound {J : Type*} [Fintype J] {k : ℕ} [NeZero k]
    (c : I → ℝ) (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1)
    (A B : J → Matrix I I ℂ) (S : ℝ) (hS : (k : ℝ) * (∑ i : I, (1 - c i)) ≤ S) :
    let A₀ := checkerboardWhitenedInput c Δ
    let A' (j : J) := checkerboardWhitenedInput c (A j)
    let B' (j : J) := checkerboardWhitenedInput c (B j)
    let m (j : J) := ∫ g, (deletionRowOutput A₀ g).trace *
      (Matrix.tracelessPart (deletionRowOutput (A' j) g) *
        Matrix.tracelessPart (deletionRowOutput (B' j) g)).trace ∂law (Fin k × I)
    ‖∑ j, m j‖ ≤ (1 - ((k : ℝ) ^ 2)⁻¹) *
      ((Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)) *
        (Real.sqrt (∑ j, frobeniusNormSq (A j)) * Real.sqrt (∑ j, frobeniusNormSq (B' j)))) := by
  intro A₀ A' B' m
  let q := (k : ℝ)⁻¹
  let H := checkerboardSignedTraceOperator (2 / (k : ℝ)) A₀
  let R := Real.sqrt (S ^ 2 + 4) / (k : ℝ) * Real.sqrt (frobeniusNormSq Δ)
  let f := 1 - ((k : ℝ) ^ 2)⁻¹
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (NeZero.pos k)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hH : H.IsHermitian :=
    checkerboardSignedTraceOperator_hermitian _ _ (checkerboard_whitened_hermitian c Δ hΔ)
  have he := checkerboardSignedTraceOperator_ray_spectral c Δ hΔ htrace hc₀ hc₁ (NeZero.pos k) S hS hH
  have hf : 0 ≤ f := by
    apply sub_nonneg.mpr
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hkR)
  have hM (j : J) : m j =
      (f : ℂ) * (A' j * checkerboardTraceAnticommutator H (B' j)).trace := by
    have h := checkerboard_signedWick (k := k) A₀ (A' j) (B' j)
    have hbracket := checkerboardTraceAnticommutator_signedOperator q A₀ (B' j)
    change checkerboardTraceAnticommutator H (B' j) = _ at hbracket
    rw [hbracket]
    simpa only [m, f, q, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_natCast] using h
  simp_rw [hM]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
  have hA : ∑ j, frobeniusNormSq (A' j) ≤ ∑ j, frobeniusNormSq (A j) :=
    Finset.sum_le_sum fun j _ ↦ checkerboard_whitened_frobenius_le c (A j) hc₀ hc₁
  exact mul_le_mul_of_nonneg_left
    ((checkerboardTraceAnticommutator_sum_bound H hH A' B' R hR he).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _)) hR)) hf

end PEPSProofs.ReadoutBorn
