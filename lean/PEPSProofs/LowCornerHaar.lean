import PEPSProofs.LowCornerHaarTrace

/-! Local Haar moments from fd:thm:lowcorner. The rotation is written
with the adjoint on the left, matching the unitary action on the
frontier input. A traceless input has traceless partial trace. -/

open Matrix TensorPower MeasureTheory Finset PermutationRepresentation
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
open PEPSProofs.ReadoutBorn
noncomputable section

namespace PEPSProofs.LowCorner

variable {I : Type*} [Fintype I] [DecidableEq I] {D p k : ℕ}

abbrev Operator (I : Type*) := Matrix I I ℂ
abbrev Rotation (D p : ℕ) := unitaryGroup (Leg D p) ℂ

def compress (X : Operator (Leg D p)) (U : Rotation D p) : Operator (Fin D) :=
  Matrix.partialTraceRight ((star U : Operator (Leg D p)) * X * (U : Operator (Leg D p)))

theorem compress_hermitian {X : Operator (Leg D p)} (hx : X.IsHermitian) (U : Rotation D p) :
    (compress X U).IsHermitian := by
  apply Matrix.partialTraceRight_isHermitian
  exact Matrix.isHermitian_conjTranspose_mul_mul U.val hx

theorem compress_continuous (X : Operator (Leg D p)) :
    Continuous (compress X) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [compress, Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.star_apply]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
    (continuous_finsetSum _ fun _ _ ↦
      (continuous_unitary_apply _ _ _).star.mul continuous_const).mul
        (continuous_unitary_apply _ _ _)

theorem trace_sq_hermitian {X : Operator I} (hx : X.IsHermitian) :
    (X * X).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  have hg : (Xᴴ * X).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
    · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm
  rwa [hx.eq] at hg

private theorem integral_replicas (X : Operator (Leg D p)) (σ : Equiv.Perm (Fin k)) :
    (∫ U, replica (compress X U) σ ∂unitaryHaar (Leg D p)) =
      (tensorPow X * unitaryTwirl (cbWardLegOperator (Fin D) (Fin p) σ)).trace := by
  let A := cbWardLegOperator (Fin D) (Fin p) σ
  let T := tensorPow (k := k) X
  have he (x : Fin k → Leg D p) := integral_mul_mul_apply T 1 _ (integrable_twirlIntegrand A)
    (T := unitaryTwirl A) (fun _ _ ↦ rfl) x x
  simp only [Matrix.mul_one] at he
  have ht : (T * unitaryTwirl A).trace =
      ∫ U, (T * (tensorPow (U : Operator (Leg D p)) * A *
        tensorPow (star U : Operator (Leg D p)))).trace ∂unitaryHaar (Leg D p) := by
    simp only [Matrix.trace, Matrix.diag_apply, he]
    rw [integral_finsetSum]
    intro x _
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun z _ ↦ ((integrable_twirlIntegrand A) z x).const_mul _
  rw [ht]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [compress, ← replica_partialTrace, tensorPow_mul, tensorPow_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [T, A, Matrix.mul_assoc]

/-- Exact selected two-copy coefficient. -/
theorem local_second (h : Pair D p) (X : Operator (Leg D p))
    (hx : X.IsHermitian) (hz : X.trace = 0) :
    (∫ U, ‖compress X U‖ ^ 2 ∂unitaryHaar (Leg D p)) =
      fOne D p * ‖X‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hs (U : Rotation D p) : ((‖compress X U‖ ^ 2 : ℝ) : ℂ) = replica (compress X U) cbWardPair := by
    rw [replica_swap, trace_sq_hermitian (compress_hermitian hx U)]
  rw [← integral_complex_ofReal]
  simp_rw [hs]
  rw [integral_replicas, two_twirl h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_two, hz]
  change _ + (fOne D p : ℂ) • replica X cbWardPair = _
  rw [replica_swap, trace_sq_hermitian hx]
  simp

/-- Exact signed fourth moment. The negative contribution of the
four-cycles is retained through the computation. -/
theorem local_fourth (h : Pair D p) (X : Operator (Leg D p))
    (hx : X.IsHermitian) (hz : X.trace = 0) :
    (∫ U, ‖compress X U‖ ^ 4 ∂unitaryHaar (Leg D p)) =
      bTwo D * ‖X‖ ^ 4 + bFour D * (X ^ 4).trace.re := by
  have hs (U : Rotation D p) : ((‖compress X U‖ ^ 4 : ℝ) : ℂ) = replica (compress X U) cbWardAll4 := by
    rw [replica_double_swap, trace_sq_hermitian (compress_hermitian hx U), ← Complex.ofReal_pow,
      ← pow_mul]
  have ht := integral_replicas X cbWardAll4
  simp_rw [← hs] at ht
  rw [integral_complex_ofReal, four_twirl h, Matrix.mul_sum, Matrix.trace_sum] at ht
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at ht
  change _ = ∑ σ, fourCoeff D σ * replica X σ at ht
  rw [four_replica_sum h X hz, trace_sq_hermitian hx, ← Complex.ofReal_pow, ← pow_mul] at ht
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul] using congrArg Complex.re ht

theorem trace_fourth_lower {X : Operator I} (hx : X.IsHermitian) :
    ‖X‖ ^ 4 ≤ (Fintype.card I : ℝ) * (X ^ 4).trace.re := by
  have ht : (X ^ 4).trace.re = ‖X * X‖ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq, trace_sq_hermitian, Complex.ofReal_re]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hx.eq]
  have he := Matrix.norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq
    (1 : Operator I) (X * X)
  rw [Matrix.conjTranspose_one, Matrix.one_mul, trace_sq_hermitian hx, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul, Matrix.frobeniusNormSq,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.trace_one, Complex.natCast_re] at he
  rw [ht]
  exact he

theorem beta_formula (h : Pair D p) :
    bTwo D + bFour D / (D * p : ℝ) = beta D * fOne D p ∧ bFour D ≤ 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [bTwo, bFour, beta, fOne]

/-- Haar fourth moment bounded by the exact table price. -/
theorem local_fourth_le (h : Pair D p) (X : Operator (Leg D p))
    (hx : X.IsHermitian) (hz : X.trace = 0) :
    (∫ U, ‖compress X U‖ ^ 4 ∂unitaryHaar (Leg D p)) ≤
      beta D * fOne D p * ‖X‖ ^ 4 := by
  have hm : 0 < (D * p : ℝ) := by
    have hd := h.bounds.1
    have hp := h.bounds.2.2.1
    have : 0 < D := by omega
    have : 0 < p := by omega
    positivity
  have ht := trace_fourth_lower hx
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm _ (X ^ 4).trace.re] at ht
  rw [local_fourth h X hx hz, ← (beta_formula h).1, add_mul]
  refine add_le_add_right ?_ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonpos_left ((div_le_iff₀ hm).mpr ht) (beta_formula h).2

end PEPSProofs.LowCorner
