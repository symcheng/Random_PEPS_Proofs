import PEPSProofs.CheckerboardCurveCovariance
import PEPSProofs.CheckerboardCurveFinite

/-! The samplewise half Hessian on the full output rows.
Its numerator is already traceless. The covariance and the
recentering use the same draw, even at a singular input. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder NNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] {k : ℕ}

def cbCurveHessian (X Y : Matrix I I ℂ) :=
  ‖X.trace • Y - Y.trace • X‖ ^ 2 / X.trace.re ^ 3

def cbCurveRows (S D : Matrix I I ℂ) (g : Sample (Fin k × I)) :=
  cbCurveHessian (deletionRowOutput S g) (deletionRowOutput D g)

theorem cbCurve_rows_nonneg {S : Matrix I I ℂ} (hS : S.PosSemidef)
    (D : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    0 ≤ cbCurveRows S D g := by
  have h : (deletionRowOutput S g).PosSemidef :=
    (hS.mul_mul_conjTranspose_same (deletionGaussianRows g)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact div_nonneg (sq_nonneg _) (pow_nonneg (Complex.nonneg_iff.mp h.trace_nonneg).1 _)

theorem measurable_cbCurveOutput (B : Matrix I I ℂ) :
    Measurable (fun g : Sample (Fin k × I) ↦ deletionRowOutput B g) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [deletionRowOutput, deletionGaussianRows, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, coordinate_apply]
  fun_prop

theorem measurable_cbCurveRows (S D : Matrix I I ℂ) :
    Measurable (cbCurveRows (k := k) S D) := by
  have hS := measurable_cbCurveOutput (k := k) S
  have hD := measurable_cbCurveOutput (k := k) D
  have ht := measurable_cbTrace hS
  have hd := measurable_cbTrace hD
  unfold cbCurveRows cbCurveHessian
  apply Measurable.div _ ((Complex.continuous_re.measurable.comp ht).pow_const 3)
  apply measurable_cbWardNorm
  apply Measurable.of_eval_matrix
  intro i j
  exact (ht.mul (hD.eval_matrix (i := i) (j := j))).sub (hd.mul (hS.eval_matrix (i := i) (j := j)))

theorem cbCurve_homogeneous (X Y : Matrix I I ℂ) {b : ℝ} (hb : 0 < b) (τ : ℂ) :
    cbCurveHessian (b • X) Y = b⁻¹ * cbCurveHessian X (Y - τ • X) := by
  have he : X.trace • (Y - τ • X) - (Y - τ • X).trace • X =
      X.trace • Y - Y.trace • X := by
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_sub, sub_smul, smul_smul, smul_eq_mul,
      mul_comm τ]
    abel
  have hd : (b • X).trace • Y - Y.trace • b • X =
      b • (X.trace • Y - Y.trace • X) := by
    rw [Matrix.trace_smul, smul_sub, smul_comm Y.trace b, smul_assoc]
  unfold cbCurveHessian
  rw [he, hd, norm_smul_of_nonneg hb.le, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    mul_pow, mul_pow, div_eq_mul_inv, mul_inv]
  field_simp

def cbCurveCenter (M D : Matrix I I ℂ) := D - D.trace • cbCurveNormalized M

theorem cbCurve_rows_center (M D : Matrix I I ℂ) (hb : 0 < M.trace.re)
    (g : Sample (Fin k × I)) :
    cbCurveRows M D g =
      M.trace.re⁻¹ * cbCurveRows (cbCurveNormalized M) (cbCurveCenter M D) g := by
  have hS : deletionRowOutput M g = M.trace.re • deletionRowOutput (cbCurveNormalized M) g := by
    simp only [deletionRowOutput, cbCurveNormalized, Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_comm ((k : ℝ)⁻¹) M.trace.re⁻¹, smul_inv_smul₀ hb.ne']
  have hD : deletionRowOutput (cbCurveCenter M D) g = deletionRowOutput D g -
      D.trace • deletionRowOutput (cbCurveNormalized M) g := by
    simp only [deletionRowOutput, cbCurveCenter, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_comm ((k : ℝ)⁻¹) D.trace]
  rw [cbCurveRows, cbCurveRows, hS, hD, cbCurve_homogeneous _ _ hb D.trace]


theorem cbCurve_center_hermitian {M D : Matrix I I ℂ}
    (hD : D.IsHermitian) (hσ : (cbCurveNormalized M).PosSemidef)
    (ht : (cbCurveNormalized M).trace = 1) :
    (cbCurveCenter M D).IsHermitian ∧ (cbCurveCenter M D).trace = 0 := by
  have hr : IsSelfAdjoint D.trace := by
    change star D.trace = D.trace
    rw [← Matrix.trace_conjTranspose, hD.eq]
  refine ⟨hD.sub (hσ.isHermitian.smul hr), ?_⟩
  rw [cbCurveCenter, Matrix.trace_sub, Matrix.trace_smul, ht, smul_eq_mul, mul_one, sub_self]

variable [DecidableEq I]

theorem cbCurve_whitened_hermitian (c : I → ℝ) {D : Matrix I I ℂ} (hD : D.IsHermitian) :
    (checkerboardWhitenedInput c D).IsHermitian := by
  change (checkerboardWhitenedInput c D)ᴴ = checkerboardWhitenedInput c D
  simp only [checkerboardWhitenedInput, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    hD.eq, Matrix.mul_assoc]
  rw [show star (fun i ↦ (Real.sqrt (c i) : ℂ)) = (fun i ↦ (Real.sqrt (c i) : ℂ)) by
    funext i; simp]

theorem cbCurve_rows_integrable (hk : 4 < k) {S : Matrix I I ℂ} (hS : S.PosSemidef)
    (hs : S.trace = 1) (D : Matrix I I ℂ) :
    Integrable (cbCurveRows S D) (law (Fin k × I)) := by
  exact cbCurve_ratio_integrable hk hS hs (cbCurve_square_moments S D) (fun _ ↦ sq_nonneg _)

/-- The remaining comparison before the reference tilt. For six rows
the integral is finite by `cbCurve_rows_integrable`. -/
def CheckerboardCurveTraceOne (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) : Prop :=
  ∀ (S D : Matrix I I ℂ) (hS : S.PosSemidef), S.trace = 1 → D.IsHermitian → D.trace = 0 →
    (∫ g, cbCurveRows S D g ∂law (Fin k × I)) ≤
      (∫ r in Set.Ioi 0, cbCurveRadial k hS.isHermitian.eigenvalues r) * ‖D‖ ^ 2

theorem cbCurve_row_factor (hk : 3 ≤ k) : 0 ≤ 1 - 1 / (k : ℝ) ^ 2 := by
  have h : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))

omit [DecidableEq I] in
theorem cbCurve_radial_nonneg (hk : 3 ≤ k) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ ∫ r in Set.Ioi 0, cbCurveRadial k v r := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have ht' := (Set.mem_Ioi.mp ht).le
  have he (i : Fin k × I) : 0 ≤ cbCurveRepeat k v i := div_nonneg (hv i.2) (Nat.cast_nonneg _)
  have hz := cbCurve_normalizer_nonneg he ht'
  unfold cbCurveRadial cbCurveRadialDensity
  have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  exact add_nonneg (mul_nonneg (cbCurve_row_factor hk) hz)
    (mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (by positivity))

theorem cbCurve_normalized_rows (hk : 4 < k) (hrow : CheckerboardCurveTraceOne I k)
    {S D : Matrix I I ℂ} (hS : S.PosSemidef) (hs : S.trace = 1)
    (hD : D.IsHermitian) (hd : D.trace = 0) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hu₁ : ∑ i, u i = 1) {a : ℝ} (ha : 0 ≤ a) :
    let c := checkerboardRayCovariance u a
    let M := checkerboardWhitenedInput c S
    let X := checkerboardWhitenedInput c D
    let σ := cbCurveNormalized M
    ∀ hσ : σ.PosSemidef,
    Integrable (cbCurveRows M X) (law (Fin k × I)) ∧
    (∫ g, cbCurveRows M X g ∂law (Fin k × I)) ≤
      M.trace.re⁻¹ * (∫ r in Set.Ioi 0, cbCurveRadial k hσ.isHermitian.eigenvalues r) *
        (1 + a * ‖σ‖ ^ 2 / 2) * ‖D‖ ^ 2 := by
  intro c M X σ hσ
  obtain ⟨hb, _, _, ht, _⟩ := cbCurve_normalized hu ha hS hs
  obtain ⟨hY, hy⟩ := cbCurve_center_hermitian (cbCurve_whitened_hermitian c hD) hσ ht
  have hi := cbCurve_rows_integrable hk hσ ht (cbCurveCenter M X)
  have hl := hrow σ (cbCurveCenter M X) hσ ht hY hy
  have he : cbCurveRows (k := k) M X = fun g ↦
      M.trace.re⁻¹ * cbCurveRows σ (cbCurveCenter M X) g := funext (cbCurve_rows_center M X hb)
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc _ _ (‖D‖ ^ 2), mul_assoc M.trace.re⁻¹]
  exact mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left (cbCurve_centered_energy hu hu₁ ha D σ hd)
      (cbCurve_radial_nonneg (by omega : 3 ≤ k) hσ.eigenvalues_nonneg))) (inv_pos.mpr hb).le

theorem cbCurve_scaled_rows (hrow : CheckerboardCurveTraceOne I 6)
    {U S D : Matrix I I ℂ} (hU : U.PosSemidef) (h₀ : U.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0)
    {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (hu₁ : ∑ i, u i = 1) (hu₂ : ∑ i, u i ^ 2 = ‖U‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    let c := checkerboardRayCovariance u (t / 12)
    let M := checkerboardWhitenedInput c S
    let X := checkerboardWhitenedInput c D
    Integrable (cbCurveRows M X) (law (Fin 6 × I)) ∧
    checkerboardGaussianRayNormalizer (cbCurveSpectrum hU) t *
        (∫ g, cbCurveRows M X g ∂law (Fin 6 × I)) ≤ cbCurveDensity (‖S‖ ^ 2) hU t * ‖D‖ ^ 2 := by
  intro c M X
  have ha : 0 ≤ t / 12 := by positivity
  have h := cbCurve_normalized hu ha hS hs
  dsimp only at h
  rw [hu₂] at h
  obtain ⟨hb, hv, hσ, h₁, hp⟩ := h
  obtain ⟨hi, hl⟩ := cbCurve_normalized_rows (by decide) hrow hS hs hD hd hu hu₁ ha hσ
  have hz := cbCurve_normalizer_nonneg (cbCurve_spectrum hU h₀).1 ht
  have hr := cbCurve_radial_at_tilt hU h₀ hσ h₁ ht (inv_pos.mpr hb).le hv hp
  refine ⟨hi, (mul_le_mul_of_nonneg_left hl hz).trans ?_⟩
  rw [← mul_assoc, mul_comm (checkerboardGaussianRayNormalizer _ _)]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end PEPSProofs.ReadoutBorn
