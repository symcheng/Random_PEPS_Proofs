import PEPSProofs.CheckerboardWardLocalZero

/-! The conditional estimates of fd:eq:checker6purity for a fixed
density and arbitrary Hermitian signal. Only the white rotations are
integrated here. No independence of the density and signal is used. -/

open Matrix MeasureTheory Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder
noncomputable section

namespace PEPSProofs.ReadoutBorn

open HigherWard

variable {L : Type*} [Fintype L] [DecidableEq L] (J : Finset L)

section

variable {p : ℕ} (S N : Op L p)

def cbWardWhitePurity (U : Rotations L p) := ‖cbWardReduced (cbWardSpin U S)‖ ^ 2

def cbWardWhiteError (U : Rotations L p) := cbWardEnergy J (cbWardSpin U N)

theorem cbWard_continuous_spin (N : Op L p) :
    Continuous (fun W : Rotations L p ↦ cbWardSpin W N) := by
  unfold cbWardSpin
  refine Continuous.matrix_mul (Continuous.matrix_mul ?_ continuous_const) ?_
  all_goals
    apply continuous_matrix
    intro i j
    simp only [rectKronecker_apply]
    apply continuous_finsetProd
    intro l _
    have h : Continuous (fun W : Rotations L p ↦ (W l).val) :=
      continuous_subtype_val.comp (continuous_apply l)
    first | exact h.star.matrix_elem _ _ | exact h.matrix_elem _ _

theorem cbWard_continuous_purity (S : Op L p) :
    Continuous (cbWardWhitePurity S) := by
  refine Continuous.pow (Continuous.norm ?_) _
  apply continuous_matrix
  intro i j
  simp only [cbWardReduced, partialTraceRight_apply, Matrix.submatrix_apply]
  exact continuous_finsetSum _ fun _ _ ↦ (cbWard_continuous_spin S).matrix_elem _ _

theorem cbWard_continuous_error (J : Finset L) (N : Op L p) :
    Continuous (cbWardWhiteError J N) := by
  unfold cbWardWhiteError cbWardEnergy
  exact continuous_finsetSum _ fun _ _ ↦
    ((cbWard_continuous_spin N).matrix_mul continuous_const).matrix_trace.norm.pow _

open TopologicalSpace in
omit [DecidableEq L] in
theorem cbWard_continuous_integrable {f : Rotations L p → ℝ} (hf : Continuous f) :
    Integrable f (cbWardHaar L (White p)) := by
  let _ : MetrizableSpace (Matrix (White p) (White p) ℂ) :=
    inferInstanceAs (MetrizableSpace (White p → White p → ℂ))
  let _ : MetrizableSpace (unitaryGroup (White p) ℂ) :=
    MetrizableSpace.subtype (unitaryGroup (White p) ℂ : Set (Matrix (White p) (White p) ℂ))
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cbWard_white_error_integrable :
    Integrable (cbWardWhiteError J N) (cbWardHaar L (White p)) := by
  exact cbWard_continuous_integrable (cbWard_continuous_error J N)

theorem cbWard_white_mixed_integrable :
    let H := cbWardWhitePurity S
    let X := cbWardWhiteError J N
    Integrable (fun U ↦ H U * X U) (cbWardHaar L (White p)) ∧
    Integrable (fun U ↦ H U ^ 2 * X U) (cbWardHaar L (White p)) := by
  have h := cbWard_continuous_purity S
  have x := cbWard_continuous_error J N
  exact ⟨cbWard_continuous_integrable (h.mul x), cbWard_continuous_integrable ((h.pow 2).mul x)⟩

/-- A common prefix weight and a finite sum preserve both moment bounds. -/
theorem cbWard_summed_moments {I : Type*} [Fintype I] (M : I → Op L p)
    {w a b : ℝ} (hw : 0 ≤ w)
    (h : ∀ i,
      let μ := cbWardHaar L (White p)
      let H := cbWardWhitePurity S
      let X := cbWardWhiteError J (M i)
      (∫ U, H U * X U ∂μ) ≤ a * ∫ U, X U ∂μ ∧
      (∫ U, H U ^ 2 * X U ∂μ) ≤ b * ∫ U, X U ∂μ) :
    let μ := cbWardHaar L (White p)
    let H := cbWardWhitePurity S
    let X := fun U ↦ w * ∑ i, cbWardWhiteError J (M i) U
    (∫ U, H U * X U ∂μ) ≤ a * ∫ U, X U ∂μ ∧
    (∫ U, H U ^ 2 * X U ∂μ) ≤ b * ∫ U, X U ∂μ := by
  intro μ H X
  have hi (i : I) := cbWard_white_mixed_integrable J S (M i)
  have hX : (∫ U, X U ∂μ) = w * ∑ i, ∫ U, cbWardWhiteError J (M i) U ∂μ := by
    unfold X
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ ↦ cbWard_white_error_integrable J (M i)]
  have step (F : Rotations L p → ℝ) (K : ℝ)
      (hi : ∀ i, Integrable (fun U ↦ F U * cbWardWhiteError J (M i) U) μ)
      (h : ∀ i, (∫ U, F U * cbWardWhiteError J (M i) U ∂μ) ≤
        K * ∫ U, cbWardWhiteError J (M i) U ∂μ) :
      (∫ U, F U * X U ∂μ) ≤ K * ∫ U, X U ∂μ := by
    rw [hX, mul_left_comm K]
    have he (U) : F U * X U = w * ∑ i, F U * cbWardWhiteError J (M i) U := by
      unfold X
      rw [mul_left_comm, ← Finset.mul_sum]
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ ↦ h i
  exact ⟨step H _ (fun i ↦ (hi i).1) (fun i ↦ (h i).1),
    step (fun U ↦ H U ^ 2) _ (fun i ↦ (hi i).2) (fun i ↦ (h i).2)⟩

end

variable (S N : CbWardWhiteOp L)

theorem cbWard_rotation_bound (hL : Fintype.card L = 3) (hp : S.PosSemidef) (ht : S.trace = 1)
    (hn : N.IsHermitian) :
    let μ := cbWardHaar L CbWardWhite
    let H := cbWardWhitePurity S
    let X := cbWardWhiteError J N
    (∫ U, H U * X U ∂μ) ≤ cbWardLegPrice false J.card * ∫ U, X U ∂μ ∧
    (∫ U, H U ^ 2 * X U ∂μ) ≤ cbWardLegPrice true J.card * ∫ U, X U ∂μ := by
  obtain ⟨M, hm, hz, he⟩ := cbWard_project_energy J hn
  have h := cbWard_raw_moments J S M hL hp ht hm hz
  simp only [cbWard_rawX_eq J (cbWard_spin_hermitian _ hm), ← he,
    cbWard_rawH_eq (cbWard_spin_hermitian _ hp.isHermitian), ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact ⟨(le_abs_self _).trans h.1, (le_abs_self _).trans h.2⟩

variable {I : Type*} [Fintype I]

/-- Sum over the Hermitian spectator coefficients with their common
prefix weight. This also covers the scalar branch with one coefficient. -/
theorem cbWard_summed_rotation (hL : Fintype.card L = 3)
    (hp : S.PosSemidef) (ht : S.trace = 1)
    (M : I → CbWardWhiteOp L) (hm : ∀ i, (M i).IsHermitian)
    {w : ℝ} (hw : 0 ≤ w) :
    let μ := cbWardHaar L CbWardWhite
    let H := cbWardWhitePurity S
    let X := fun U ↦ w * ∑ i, cbWardWhiteError J (M i) U
    (∫ U, H U * X U ∂μ) ≤ cbWardLegPrice false J.card * ∫ U, X U ∂μ ∧
    (∫ U, H U ^ 2 * X U ∂μ) ≤ cbWardLegPrice true J.card * ∫ U, X U ∂μ := by
  exact cbWard_summed_moments J S M hw fun i ↦ cbWard_rotation_bound J S (M i) hL hp ht (hm i)

end PEPSProofs.ReadoutBorn
