import QICLean.Representation.UnitaryTwirl
import QICLean.Algebra.SwapTrace
import QICLean.Algebra.MatrixAux
import QICLean.Analysis.RectangularTraceNormTruncation
import Mathlib.Tactic.LinearCombination

/-! Two-copy Haar averages for a traceless output observable. -/

open MeasureTheory Matrix TensorPower PermutationRepresentation Finset
open scoped Matrix Kronecker Matrix.Norms.Frobenius ComplexOrder

namespace PEPSProofs.FrontierHaar

noncomputable section

abbrev TwoCopy (n : ℕ) := Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ

private def twoIndex (n : ℕ) : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
  (finTwoArrowEquiv (Fin n)).symm

private def copySwap (n : ℕ) : TwoCopy n :=
  permOp (copyPerm (Fin n) 2) (Equiv.swap 0 1)

private theorem copySwap_reindex (n : ℕ) :
    (copySwap n).submatrix (twoIndex n) (twoIndex n) = Matrix.swapMatrix n := by
  ext ⟨i, j⟩ ⟨p, q⟩
  simp only [Matrix.submatrix_apply, copySwap, permOp_apply_apply, Matrix.swapMatrix_apply]
  congr 1
  apply propext
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact ⟨by simpa [twoIndex] using h0.symm, by simpa [twoIndex] using h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i <;> simp [twoIndex]

private theorem tensorPow_two_reindex {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (tensorPow (k := 2) B).submatrix (twoIndex n) (twoIndex n) = B ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨p, q⟩
  simp [twoIndex, tensorPow_apply, Fin.prod_univ_two, Matrix.kroneckerMap_apply]

private theorem trace_copySwap_mul_tensorPow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (copySwap n * tensorPow (k := 2) B).trace = (B * B).trace := by
  rw [← Matrix.trace_submatrix_equiv (e := twoIndex n), ← Matrix.submatrix_mul_equiv _ _ _ (twoIndex n),
    copySwap_reindex, tensorPow_two_reindex, Matrix.trace_swapMatrix_mul_kronecker]

private theorem trace_copySwap (n : ℕ) : (copySwap n).trace = (n : ℂ) := by
  simpa only [tensorPow_one, mul_one, Matrix.trace_one, Fintype.card_fin] using
    trace_copySwap_mul_tensorPow (1 : Matrix (Fin n) (Fin n) ℂ)

private theorem copySwap_mul_self (n : ℕ) : copySwap n * copySwap n = 1 := by
  have hswap : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) * Equiv.swap 0 1 = 1 := by decide
  rw [copySwap, ← map_mul, hswap, map_one]

private theorem trace_mul_unitaryTwirl_integral {n : ℕ} (A T : TwoCopy n) :
    (T * unitaryTwirl A).trace =
      ∫ U, (T * (tensorPow (k := 2) (U : Matrix (Fin n) (Fin n) ℂ) * A *
        tensorPow (k := 2) (star U : Matrix (Fin n) (Fin n) ℂ))).trace ∂(unitaryHaar (Fin n)) := by
  have he (x : Fin 2 → Fin n) := integral_mul_mul_apply T 1 _ (integrable_twirlIntegrand A)
    (T := unitaryTwirl A) (fun _ _ ↦ rfl) x x
  simp only [mul_one] at he
  simp only [Matrix.trace, Matrix.diag_apply, he]
  rw [integral_finsetSum]
  intro x _
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun z _ ↦ ((integrable_twirlIntegrand A) z x).const_mul _

private theorem trace_mul_unitaryTwirl_of_commute {n : ℕ} (A T : TwoCopy n)
    (hcomm : ∀ U : unitaryGroup (Fin n) ℂ, Commute T (tensorPow (k := 2) (U : Matrix (Fin n) (Fin n) ℂ))) :
    (T * unitaryTwirl A).trace = (T * A).trace := by
  rw [trace_mul_unitaryTwirl_integral]
  have hconst (U : unitaryGroup (Fin n) ℂ) :
      (T * (tensorPow (k := 2) (U : Matrix (Fin n) (Fin n) ℂ) * A *
        tensorPow (k := 2) (star U : Matrix (Fin n) (Fin n) ℂ))).trace = (T * A).trace := by
    let B := tensorPow (k := 2) (U : Matrix (Fin n) (Fin n) ℂ)
    let C := tensorPow (k := 2) (star U : Matrix (Fin n) (Fin n) ℂ)
    have hCB : C * B = 1 := by
      rw [← tensorPow_mul, (mem_unitaryGroup_iff'.mp U.property), tensorPow_one]
    calc
      _ = (B * (T * A) * C).trace := by
        change (T * (B * A * C)).trace = _
        rw [← mul_assoc, ← mul_assoc, (hcomm U).eq, mul_assoc]
        simp only [B, mul_assoc]
      _ = (C * B * (T * A)).trace := by rw [Matrix.trace_mul_comm, ← mul_assoc]
      _ = _ := by rw [hCB, one_mul]
  simp [hconst]

private theorem perm_two_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} := by
  decide +kernel

private theorem labelProj_eq_copySwap_span {n : ℕ} (l : IrrepLabel (Equiv.Perm (Fin 2))) :
    labelProj (copyPerm (Fin n) 2) l =
      (IrrepLabel.centralIdem l).coeff 1 • (1 : TwoCopy n) +
        (IrrepLabel.centralIdem l).coeff (Equiv.swap 0 1) • copySwap n := by
  rw [labelProj, groupAlgebraRep_eq_sum, perm_two_univ, Finset.sum_insert, Finset.sum_singleton]
  · rw [(permOp (copyPerm (Fin n) 2)).map_one, copySwap]
  · decide

private theorem unitaryTwirl_tensorPow_eq_copySwap_span {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ a b : ℂ, unitaryTwirl (tensorPow (k := 2) B) = a • (1 : TwoCopy n) + b • copySwap n := by
  obtain ⟨c, hc, _⟩ := unitaryTwirl_eq_sum_labelProj
    (fun σ ↦ commute_permOp_copyPerm_tensorPow B σ)
  refine ⟨∑ l : IrrepLabel (Equiv.Perm (Fin 2)), c l * (IrrepLabel.centralIdem l).coeff 1,
    ∑ l : IrrepLabel (Equiv.Perm (Fin 2)), c l * (IrrepLabel.centralIdem l).coeff (Equiv.swap 0 1), ?_⟩
  rw [hc]
  simp only [labelProj_eq_copySwap_span, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]

private theorem tensorPow_two_trace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (tensorPow (k := 2) B).trace = B.trace ^ 2 := by
  rw [← Matrix.trace_submatrix_equiv (e := twoIndex n), tensorPow_two_reindex, Matrix.trace_kronecker,
    pow_two]

/-- The exact two-copy Haar twirl of a traceless observable, expanded in
identity and swap. Its coefficients come from the two invariant traces. -/
private theorem unitaryTwirl_tensorPow_traceless {n : ℕ} (hn : 1 < n)
    (B : Matrix (Fin n) (Fin n) ℂ) (htrace : B.trace = 0) :
    let c := (B * B).trace / ((n : ℂ) ^ 2 - 1)
    unitaryTwirl (tensorPow (k := 2) B) = (-c / (n : ℂ)) • (1 : TwoCopy n) + c • copySwap n := by
  obtain ⟨a, b, hab⟩ := unitaryTwirl_tensorPow_eq_copySwap_span B
  have h1 := trace_mul_unitaryTwirl_of_commute (tensorPow (k := 2) B) 1 (fun _ ↦ Commute.one_left _)
  simp only [one_mul, hab, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, trace_copySwap, tensorPow_two_trace,
    htrace, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h1
  have h2 := trace_mul_unitaryTwirl_of_commute (tensorPow (k := 2) B) (copySwap n)
    (fun U ↦ commute_permOp_copyPerm_tensorPow (U : Matrix (Fin n) (Fin n) ℂ) _)
  simp only [hab, Matrix.mul_add, Matrix.mul_smul, mul_one, copySwap_mul_self, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, trace_copySwap, Matrix.trace_one, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, trace_copySwap_mul_tensorPow] at h2
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zero_lt_one.trans hn))
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hsqR : (n : ℝ) ^ 2 - 1 ≠ 0 := by
    apply ne_of_gt
    have hsq := mul_lt_mul_of_pos_left hn1 (zero_lt_one.trans hn1)
    nlinarith
  have hsq : (n : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hsqR
  have hsum : a * (n : ℂ) + b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hn0
    linear_combination h1
  have hb : b = (B * B).trace / ((n : ℂ) ^ 2 - 1) := by
    apply (eq_div_iff hsq).mpr
    linear_combination h2 - hsum
  have ha : a = -b / (n : ℂ) := by
    apply (eq_div_iff hn0).mpr
    linear_combination hsum
  rw [hab, ha, hb]

private def pairProbe {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) : TwoCopy n :=
  (A ⊗ₖ C).submatrix (twoIndex n).symm (twoIndex n).symm

private theorem pairProbe_reindex {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) :
    (pairProbe A C).submatrix (twoIndex n) (twoIndex n) = A ⊗ₖ C := by
  ext x y
  simp [pairProbe]

private theorem trace_pairProbe {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) :
    (pairProbe A C).trace = A.trace * C.trace := by
  rw [pairProbe, Matrix.trace_submatrix_equiv, Matrix.trace_kronecker]

private theorem trace_pairProbe_mul_swap {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) :
    (pairProbe A C * copySwap n).trace = (A * C).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.trace_submatrix_equiv (e := twoIndex n),
    ← Matrix.submatrix_mul_equiv _ _ _ (twoIndex n), copySwap_reindex,
    pairProbe_reindex, Matrix.trace_swapMatrix_mul_kronecker]

private theorem trace_pairProbe_mul_tensorPow {n : ℕ} (A C B : Matrix (Fin n) (Fin n) ℂ) :
    (pairProbe A C * tensorPow (k := 2) B).trace = (A * B).trace * (C * B).trace := by
  rw [← Matrix.trace_submatrix_equiv (e := twoIndex n), ← Matrix.submatrix_mul_equiv _ _ _ (twoIndex n),
    pairProbe_reindex, tensorPow_two_reindex, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private theorem integral_trace_pairProbe_mul_tensorPow {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hB : B.IsHermitian) :
    (∫ U : unitaryGroup (Fin n) ℂ, ‖(A * ((U : Matrix (Fin n) (Fin n) ℂ) * B *
      (star U : Matrix (Fin n) (Fin n) ℂ))).trace‖ ^ 2 ∂(unitaryHaar (Fin n))) =
      (pairProbe A Aᴴ * unitaryTwirl (tensorPow (k := 2) B)).trace.re := by
  rw [trace_mul_unitaryTwirl_integral]
  have hint : Integrable (fun U : unitaryGroup (Fin n) ℂ =>
      (pairProbe A Aᴴ * (tensorPow (k := 2) (U : Matrix (Fin n) (Fin n) ℂ) * tensorPow (k := 2) B *
        tensorPow (k := 2) (star U : Matrix (Fin n) (Fin n) ℂ))).trace) (unitaryHaar (Fin n)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun x _ ↦
      integrable_finsetSum _ fun y _ ↦ ((integrable_twirlIntegrand (tensorPow (k := 2) B)) y x).const_mul _
  rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  apply integral_congr_ae
  filter_upwards [] with U
  let C : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ) * B *
    (star U : Matrix (Fin n) (Fin n) ℂ)
  have hC : Cᴴ = C := by
    change (((U : Matrix (Fin n) (Fin n) ℂ) * B *
      (star U : Matrix (Fin n) (Fin n) ℂ)))ᴴ = C
    simp [C, ← Matrix.star_eq_conjTranspose, hB.isSelfAdjoint.star_eq, mul_assoc]
  have hconj : (Aᴴ * C).trace = star (A * C).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hC, Matrix.trace_mul_comm]
  rw [← tensorPow_mul, ← tensorPow_mul, trace_pairProbe_mul_tensorPow]
  change ‖(A * C).trace‖ ^ 2 = ((A * C).trace * (Aᴴ * C).trace).re
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem trace_gram_eq_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm

/-- Exact Haar-averaged squared readout against a traceless Hermitian
observable. For a spectator block `A` the subtraction removes the square
of the identity component of that block. -/
theorem haar_squared_traceless_readout {n : ℕ} (hn : 1 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) (htrace : B.trace = 0) :
    (∫ U : unitaryGroup (Fin n) ℂ, ‖(A * ((U : Matrix (Fin n) (Fin n) ℂ) * B *
      (star U : Matrix (Fin n) (Fin n) ℂ))).trace‖ ^ 2 ∂(unitaryHaar (Fin n))) =
      (‖B‖ ^ 2 / ((n : ℝ) ^ 2 - 1)) * (‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / (n : ℝ)) := by
  have hBnorm : (B * B).trace = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = (Bᴴ * B).trace := congrArg (fun M ↦ (M * B).trace) hB.symm
      _ = _ := trace_gram_eq_norm_sq B
  have hAnorm : (A * Aᴴ).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, trace_gram_eq_norm_sq]
  have hAtr : A.trace * Aᴴ.trace = ((‖A.trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_trace_pairProbe_mul_tensorPow A B hB, unitaryTwirl_tensorPow_traceless hn B htrace,
    Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, trace_pairProbe,
    trace_pairProbe_mul_swap, hAnorm, hAtr, hBnorm]
  have hcast :
      (-((‖B‖ ^ 2 : ℝ) : ℂ) / ((n : ℂ) ^ 2 - 1) / (n : ℂ)) * ((‖A.trace‖ ^ 2 : ℝ) : ℂ) +
        ((‖B‖ ^ 2 : ℝ) : ℂ) / ((n : ℂ) ^ 2 - 1) * ((‖A‖ ^ 2 : ℝ) : ℂ) =
      (((‖B‖ ^ 2 / ((n : ℝ) ^ 2 - 1)) * (‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / (n : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  simpa only [Complex.ofReal_re, neg_div] using congrArg Complex.re hcast

/-- An observable of the kept output, lifted by the identity on its bath. -/
def bathLift (a : ℕ) {b : ℕ} (B : Matrix (Fin b) (Fin b) ℂ) :
    Matrix (Fin (a * b)) (Fin (a * b)) ℂ :=
  ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem bathLift_isHermitian (a : ℕ) {b : ℕ} {B : Matrix (Fin b) (Fin b) ℂ}
    (hB : B.IsHermitian) : (bathLift a B).IsHermitian := by
  apply IsHermitian.submatrix
  change ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ B)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB.eq]

theorem bathLift_trace (a : ℕ) {b : ℕ} (B : Matrix (Fin b) (Fin b) ℂ) :
    (bathLift a B).trace = (a : ℂ) * B.trace := by
  rw [bathLift, Matrix.trace_submatrix_equiv, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_fin]

theorem bathLift_frobenius_sq (a : ℕ) {b : ℕ} (B : Matrix (Fin b) (Fin b) ℂ) :
    ‖bathLift a B‖ ^ 2 = (a : ℝ) * ‖B‖ ^ 2 := by
  rw [bathLift, Matrix.frobenius_norm_submatrix_equiv,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    Matrix.trace_conjTranspose_mul_self_re_kronecker,
    Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq B,
    Matrix.conjTranspose_one, one_mul, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]

theorem integrable_haar_squared_readout {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Integrable (fun U : unitaryGroup (Fin n) ℂ ↦ ‖(A *
      ((U : Matrix (Fin n) (Fin n) ℂ) * B * (star U : Matrix (Fin n) (Fin n) ℂ))).trace‖ ^ 2)
      (unitaryHaar (Fin n)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
  refine (continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦ ?_))).norm.pow 2
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (continuous_finsetSum _ fun l _ ↦ (continuous_unitary_apply (Fin n) j l).mul continuous_const).mul
      (continuous_unitary_apply (Fin n) i k).star)

/-- Summing the squared coordinates in a normalized traceless output family
gives the exact spectator factor. In the paper the family is an orthonormal
basis of the sector that is traceless on each selected leg. -/
theorem haar_spectator_coordinate_sum {ι : Type*} [Fintype ι] {a b : ℕ} (hk : 1 < a * b)
    (A : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (basis : ι → Matrix (Fin b) (Fin b) ℂ)
    (hermitian : ∀ i, (basis i).IsHermitian) (traceless : ∀ i, (basis i).trace = 0)
    (normalized : ∀ i, ‖basis i‖ ^ 2 = 1) :
    (∫ U : unitaryGroup (Fin (a * b)) ℂ,
      ∑ i, ‖(A * ((U : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) * bathLift a (basis i) *
        (star U : Matrix (Fin (a * b)) (Fin (a * b)) ℂ))).trace‖ ^ 2
        ∂(unitaryHaar (Fin (a * b)))) =
      ((a : ℝ) * Fintype.card ι / (((a * b : ℕ) : ℝ) ^ 2 - 1)) *
        (‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / (a * b : ℕ)) := by
  have htr (i : ι) : (bathLift a (basis i)).trace = 0 := by rw [bathLift_trace, traceless i, mul_zero]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_haar_squared_readout A (bathLift a (basis i)))]
  simp_rw [haar_squared_traceless_readout hk A _ (bathLift_isHermitian a (hermitian _)) (htr _),
    bathLift_frobenius_sq, normalized, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The bond-five specialization has `(5² - 1)^o` basis directions for
`o` selected legs. Its coefficient is `a * (5² - 1)^o / (k² - 1)`. -/
theorem haar_spectator_five_coordinate_sum {ι : Type*} [Fintype ι] {a o : ℕ} (hk : 1 < a * 5 ^ o)
    (hcount : Fintype.card ι = 24 ^ o)
    (A : Matrix (Fin (a * 5 ^ o)) (Fin (a * 5 ^ o)) ℂ)
    (basis : ι → Matrix (Fin (5 ^ o)) (Fin (5 ^ o)) ℂ)
    (hermitian : ∀ i, (basis i).IsHermitian) (traceless : ∀ i, (basis i).trace = 0)
    (normalized : ∀ i, ‖basis i‖ ^ 2 = 1) :
    (∫ U : unitaryGroup (Fin (a * 5 ^ o)) ℂ,
      ∑ i, ‖(A * ((U : Matrix (Fin (a * 5 ^ o)) (Fin (a * 5 ^ o)) ℂ) * bathLift a (basis i) *
        (star U : Matrix (Fin (a * 5 ^ o)) (Fin (a * 5 ^ o)) ℂ))).trace‖ ^ 2
        ∂(unitaryHaar (Fin (a * 5 ^ o)))) =
      ((a : ℝ) * (24 : ℝ) ^ o / (((a * 5 ^ o : ℕ) : ℝ) ^ 2 - 1)) *
        (‖A‖ ^ 2 - ‖A.trace‖ ^ 2 / (a * 5 ^ o : ℕ)) := by
  simpa only [hcount, Nat.cast_pow, Nat.cast_ofNat] using
    haar_spectator_coordinate_sum hk A basis hermitian traceless normalized

end

end PEPSProofs.FrontierHaar
