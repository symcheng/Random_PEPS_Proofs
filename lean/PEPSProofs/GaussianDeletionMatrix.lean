import PEPSProofs.GaussianDeletionScalar
import PEPSProofs.FrontierFiveBasis
import PEPSProofs.GaussianDeletionProjection

/-! The Gaussian matrix charge with an arbitrary positive trace-one denominator. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius

namespace PEPSProofs

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

/-- The normalized Gaussian row contraction before selecting its output observable. -/
noncomputable def deletionRowOutput (B : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    Matrix (Fin k) (Fin k) ℂ :=
  (k : ℝ)⁻¹ • (deletionGaussianRows g * B * (deletionGaussianRows g)ᴴ)

omit [DecidableEq I] in
theorem deletionRowOutput_pairing (H : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix I I ℂ) (g : Sample (Fin k × I)) :
    deletionRawQuadratic (deletionRowCoefficient (fun r : Fin k × Fin k => H r.2 r.1)
      (fun ij : I × I => B ij.1 ij.2)) g = (deletionRowOutput B g * H).trace := by
  let term (r : Fin k × Fin k) (ij : I × I) :=
    H r.2 r.1 * B ij.1 ij.2 / (k : ℂ) *
      (coordinate (r.1, ij.1) g * conj (coordinate (r.2, ij.2) g))
  calc
    _ = ∑ q : (Fin k × Fin k) × (I × I), term q.1 q.2 := by
      unfold deletionRawQuadratic
      exact Fintype.sum_equiv (Equiv.prodProdProdComm (Fin k) I (Fin k) I) _ _
        (fun _ => by simp only [deletionRowCoefficient, Equiv.prodProdProdComm, Equiv.coe_fn_mk,
          Fintype.card_fin, term])
    _ = ∑ r : Fin k × Fin k, ∑ ij : I × I, term r ij := Fintype.sum_prod_type _
    _ = _ := by
      simp only [Fintype.sum_prod_type, deletionRowOutput, deletionGaussianRows, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      refine Fintype.sum_congr _ _ fun r => Fintype.sum_congr _ _ fun s => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun j => ?_
      refine Fintype.sum_congr _ _ fun i => ?_
      unfold term
      ring

private theorem deletion_gaussian_rows_rotate (U : Matrix.unitaryGroup I ℂ) (g : Sample (Fin k × I)) :
    deletionGaussianRows (gaussianRotateRows k U g) = deletionGaussianRows g * ((U : Matrix I I ℂ)ᴴ)ᵀ := by
  ext r i
  simp only [deletionGaussianRows, Matrix.mul_apply, Matrix.transpose_apply, coordinate_gaussianRotateRows]
  exact Fintype.sum_congr _ _ fun j => mul_comm _ _

private theorem deletion_row_output_rotate (U : Matrix.unitaryGroup I ℂ) (B : Matrix I I ℂ)
    (g : Sample (Fin k × I)) :
    deletionRowOutput (((U : Matrix I I ℂ)ᴴ * Bᵀ * (U : Matrix I I ℂ))ᵀ) (gaussianRotateRows k U g) =
      deletionRowOutput B g := by
  let V := (U : Matrix I I ℂ)
  let W := Vᵀ
  let G := deletionGaussianRows g
  have hAdj : (Vᴴ)ᵀ = Wᴴ := rfl
  have hW : Wᴴ * W = 1 := by
    rw [← hAdj, ← Matrix.transpose_mul, show V * Vᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.transpose_one]
  have hB : (Vᴴ * Bᵀ * V)ᵀ = W * B * Wᴴ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAdj, W, Matrix.mul_assoc]
  rw [deletionRowOutput, deletionRowOutput, deletion_gaussian_rows_rotate, hB, hAdj,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  change (k : ℝ)⁻¹ • ((G * Wᴴ) * (W * B * Wᴴ) * (W * Gᴴ)) = (k : ℝ)⁻¹ • (G * B * Gᴴ)
  congr 1
  calc
    _ = G * (Wᴴ * W) * B * (Wᴴ * W) * Gᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one, Matrix.mul_one]

omit [DecidableEq I] in
private theorem measurable_deletionRowOutput_pairing (H : Matrix (Fin k) (Fin k) ℂ) (B : Matrix I I ℂ) :
    Measurable (fun g : Sample (Fin k × I) => (deletionRowOutput B g * H).trace) := by
  simp only [← deletionRowOutput_pairing, deletionRawQuadratic, coordinate_apply]
  fun_prop

private theorem deletion_row_density_diagonal_integral (hk : 2 < k) (H : Matrix (Fin k) (Fin k) ℂ)
    (hH : H.trace = 0) (B : Matrix I I ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) :
    let f := fun g : Sample (Fin k × I) => Complex.normSq
      ((deletionRowOutput B g * H).trace / (gaussianProbeTrace (Matrix.diagonal fun i => (w i : ℂ)) g : ℂ))
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      ((∑ r : Fin k × Fin k, Complex.normSq (H r.2 r.1)) * ∑ j : I × I, Complex.normSq (B j.1 j.2)) /
        (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  intro f
  have hk₂ : (2 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : 0 < (k : ℝ) - 1 := by linarith
  have hf : Measurable f := by
    unfold f
    exact Complex.continuous_normSq.measurable.comp ((measurable_deletionRowOutput_pairing H B).div
      (Complex.continuous_ofReal.measurable.comp (measurable_gaussianProbeTrace _)))
  apply deletion_integrable_and_integral_le hf (fun _ => Complex.normSq_nonneg _)
    (div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)) (mul_nonneg hk₁.le (sub_nonneg.mpr hk₂.le)))
  simp only [f, ← deletionRowOutput_pairing, ← deletionTraceReadout_eq_probe, Complex.normSq_div,
    Complex.normSq_ofReal, ← pow_two]
  simpa only [div_eq_mul_inv, Fintype.card_fin] using
    deletion_row_observable_inverse_second (fun r : Fin k × Fin k => H r.2 r.1)
      (fun j : I × I => B j.1 j.2) hH w hw hSum (by simpa)

/-- The matrix charge of any single trace-free row observable for the
actual non-diagonal density denominator. -/
theorem deletion_row_density_integral (hk : 2 < k) (H : Matrix (Fin k) (Fin k) ℂ)
    (hH : H.trace = 0) (B T : Matrix I I ℂ) (hT : T.PosSemidef) (hTrace : T.trace = 1) :
    let f := fun g : Sample (Fin k × I) => Complex.normSq
      ((deletionRowOutput B g * H).trace / (gaussianProbeTrace Tᵀ g : ℂ))
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      ((∑ r : Fin k × Fin k, Complex.normSq (H r.2 r.1)) * ∑ j : I × I, Complex.normSq (B j.1 j.2)) /
        (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  intro f
  let U := hT.transpose.isHermitian.eigenvectorUnitary
  let V := (U : Matrix I I ℂ)
  let w := hT.transpose.isHermitian.eigenvalues
  let B' := (Vᴴ * Bᵀ * V)ᵀ
  let D := Matrix.diagonal fun i => (w i : ℂ)
  let μ := law (Fin k × I)
  let R := gaussianRotateRows k U
  let f' := fun g : Sample (Fin k × I) => Complex.normSq
    ((deletionRowOutput B' g * H).trace / (gaussianProbeTrace D g : ℂ))
  have hD : Vᴴ * Tᵀ * V = D := by
    have h := hT.transpose.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hw : ∀ i, 0 ≤ w i := hT.transpose.eigenvalues_nonneg
  have hSum : ∑ i, w i = 1 := by
    have h : Tᵀ.trace.re = ∑ i, ((w i : ℂ)).re := by
      rw [← Complex.re_sum]
      exact congrArg Complex.re hT.transpose.isHermitian.trace_eq_sum_eigenvalues
    rw [Matrix.trace_transpose, hTrace, Complex.one_re] at h
    simpa only [Complex.ofReal_re] using h.symm
  have hDiag := deletion_row_density_diagonal_integral hk H hH B' w hw hSum
  change Integrable f' μ ∧ _ at hDiag
  have hRotate (g : Sample (Fin k × I)) : f' (R g) = f g := by
    have hDen : gaussianProbeTrace D (R g) = gaussianProbeTrace Tᵀ g := by
      rw [← hD, gaussianProbeTrace, gaussianProbeTrace, gaussianProbeMatrix_rotate]
      let C := gaussianProbeMatrix g
      have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
      change ((Vᴴ * Tᵀ * V) * (Vᴴ * C * V)).trace.re = (Tᵀ * C).trace.re
      have hMul : (Vᴴ * Tᵀ * V) * (Vᴴ * C * V) = Vᴴ * (Tᵀ * C) * V := calc
        _ = (Vᴴ * Tᵀ) * (V * Vᴴ) * (C * V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hMul, Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
    simp only [f', f, hDen, show deletionRowOutput B' (R g) = _ from deletion_row_output_rotate U B g]
  have hRotation := gaussianRotateRows_measurePreserving k U
  have hMap : Integrable f' (Measure.map R μ) := by rw [hRotation.map_eq]; exact hDiag.1
  have hComp : Integrable (fun g => f' (R g)) μ :=
    (integrable_map_measure hMap.aestronglyMeasurable hRotation.aemeasurable).mp hMap
  refine ⟨by simpa only [hRotate] using hComp, ?_⟩
  calc
    _ = ∫ g, f' (R g) ∂μ := by simp only [hRotate, μ]
    _ = ∫ g, f' g ∂μ := by
      have h := integral_map hRotation.aemeasurable hMap.aestronglyMeasurable
      rw [hRotation.map_eq] at h
      exact h.symm
    _ ≤ _ := by
      convert hDiag.2 using 1
      simpa only [B', Matrix.transpose_apply] using
        congrArg (fun x => ((∑ r : Fin k × Fin k, Complex.normSq (H r.2 r.1)) * x) /
          (((k : ℝ) - 1) * ((k : ℝ) - 2))) (deletion_unitary_conj_frobenius_sq U Bᵀ).symm

/-- Summing the product-basis observables gives the normalized matrix charge. -/
private theorem deletionMatrixCharge_eq {d a : ℝ} {o : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hk : 2 < a * d ^ o) :
    a * (d ^ 2 - 1) ^ o / ((a * d ^ o - 1) * (a * d ^ o - 2)) =
      ((a * d ^ o) ^ 2 / ((a * d ^ o - 1) * (a * d ^ o - 2))) * (1 - 1 / d ^ 2) ^ o / a := by
  have hp : (1 - 1 / d ^ 2) ^ o = (d ^ 2 - 1) ^ o / (d ^ o) ^ 2 := by
    have h : 1 - 1 / d ^ 2 = (d ^ 2 - 1) / d ^ 2 := by field_simp [hd.ne']
    rw [h, div_pow, ← pow_mul, Nat.mul_comm 2 o, pow_mul]
  rw [hp]
  have hk₁ : 0 < a * d ^ o - 1 := by linarith
  have hk₂ : 0 < a * d ^ o - 2 := sub_pos.mpr hk
  field_simp [hd.ne']

/-- The trace-free product output observables, with each spectator
block evaluated using the same Gaussian draw and positive density denominator. -/
theorem deletion_matrix_integral {S : Type*} [Fintype S] {D a o : ℕ} [NeZero D] (ho : 0 < o)
    (hk : 2 < a * D ^ o) (blocks : S → Matrix I I ℂ) (T : Matrix I I ℂ)
    (hT : T.PosSemidef) (hTrace : T.trace = 1) :
    let k := a * D ^ o
    let H := fun j : Fin o → (FrontierTracelessBasis.Direction D) =>
      FrontierHaar.bathLift a (FrontierTracelessBasis.numberedObservable j)
    let f := fun g : Sample (Fin k × I) => ∑ q : (Fin o → (FrontierTracelessBasis.Direction D)) × S, Complex.normSq
      ((deletionRowOutput (blocks q.2) g * H q.1).trace / (gaussianProbeTrace Tᵀ g : ℂ))
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / (D : ℝ) ^ 2) ^ o / (a : ℝ)) *
        ∑ s : S, ∑ j : I × I, Complex.normSq (blocks s j.1 j.2) := by
  intro k H f
  have hH (j : Fin o → (FrontierTracelessBasis.Direction D)) : (H j).trace = 0 := by
    change (FrontierHaar.bathLift a (FrontierTracelessBasis.numberedObservable j)).trace = 0
    rw [FrontierHaar.bathLift_trace, FrontierTracelessBasis.numberedObservable_trace ho, mul_zero]
  have hNorm (j : Fin o → (FrontierTracelessBasis.Direction D)) :
      (∑ r : Fin k × Fin k, Complex.normSq (H j r.2 r.1)) = (a : ℝ) := by
    simp only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq,
      ← Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
      Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
    change ‖FrontierHaar.bathLift a (FrontierTracelessBasis.numberedObservable j)‖ ^ 2 = _
    rw [FrontierHaar.bathLift_frobenius_sq, FrontierTracelessBasis.numberedObservable_frobenius_sq, mul_one]
  let fEntry := fun (q : (Fin o → (FrontierTracelessBasis.Direction D)) × S) (g : Sample (Fin k × I)) =>
    Complex.normSq ((deletionRowOutput (blocks q.2) g * H q.1).trace / (gaussianProbeTrace Tᵀ g : ℂ))
  have hEntry (q : (Fin o → (FrontierTracelessBasis.Direction D)) × S) :=
    deletion_row_density_integral hk (H q.1) (hH q.1) (blocks q.2) T hT hTrace
  refine ⟨integrable_finsetSum _ (fun q _ => (hEntry q).1), ?_⟩
  change (∫ g, ∑ q, fEntry q g ∂law (Fin k × I)) ≤ _
  rw [integral_finsetSum _ (fun q _ => (hEntry q).1)]
  have ha : 0 < a := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hk
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hk' : (2 : ℝ) < (a : ℝ) * (D : ℝ) ^ o := by exact_mod_cast hk
  calc
    _ ≤ ∑ q : (Fin o → (FrontierTracelessBasis.Direction D)) × S,
        (a : ℝ) * (∑ j : I × I, Complex.normSq (blocks q.2 j.1 j.2)) /
          (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
      refine Finset.sum_le_sum fun q _ => ?_
      have h := (hEntry q).2
      rw [hNorm] at h
      exact h
    _ = ((a : ℝ) * ((D : ℝ) ^ 2 - 1) ^ o / (((k : ℝ) - 1) * ((k : ℝ) - 2))) *
        ∑ s : S, ∑ j : I × I, Complex.normSq (blocks s j.1 j.2) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        FrontierTracelessBasis.card_product_directions, Nat.cast_pow,
        Nat.cast_sub (show 1 ≤ D ^ 2 from one_le_pow₀ (NeZero.pos D)), Nat.cast_one]
      ring
    _ = _ := by
      simp only [k, Nat.cast_mul, Nat.cast_pow]
      have hd : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
      exact congrArg (· * ∑ s : S, ∑ j : I × I, Complex.normSq (blocks s j.1 j.2))
        (deletionMatrixCharge_eq hd ha' hk')

/-- The actual `24^o` trace-free output observables, with each spectator
block evaluated using the same Gaussian draw and positive density denominator. -/
theorem deletion_matrix_five_integral {S : Type*} [Fintype S] {a o : ℕ} (ho : 0 < o)
    (hk : 2 < a * 5 ^ o) (blocks : S → Matrix I I ℂ) (T : Matrix I I ℂ)
    (hT : T.PosSemidef) (hTrace : T.trace = 1) :
    let k := a * 5 ^ o
    let H := fun j : Fin o → FrontierFiveBasis.Direction =>
      FrontierHaar.bathLift a (FrontierFiveBasis.numberedObservable j)
    let f := fun g : Sample (Fin k × I) => ∑ q : (Fin o → FrontierFiveBasis.Direction) × S, Complex.normSq
      ((deletionRowOutput (blocks q.2) g * H q.1).trace / (gaussianProbeTrace Tᵀ g : ℂ))
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / 25) ^ o / (a : ℝ)) *
        ∑ s : S, ∑ j : I × I, Complex.normSq (blocks s j.1 j.2) := by
  intro k H f
  rw [show (1 - 1 / 25 : ℝ) = 1 - 1 / ((5 : ℕ) : ℝ) ^ 2 by norm_num]
  exact deletion_matrix_integral (D := 5) ho hk blocks T hT hTrace

omit [DecidableEq I] in
/-- Testing the full row output against the lifted observable is exactly
testing the visible subsystem after tracing out the bath. -/
theorem deletionRowOutput_bath_trace {a b : ℕ} (H : Matrix (Fin b) (Fin b) ℂ)
    (B : Matrix I I ℂ) (g : Sample (Fin (a * b) × I)) :
    let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
    (deletionRowOutput B g * FrontierHaar.bathLift a H).trace =
      (Matrix.partialTraceLeft ((deletionRowOutput B g).submatrix e e) * H).trace := by
  intro e
  have hObs : (FrontierHaar.bathLift a H).submatrix e e = (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ H := by
    ext i j
    exact congrArg₂ ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ H) (e.symm_apply_apply i) (e.symm_apply_apply j)
  calc
    _ = ((deletionRowOutput B g * FrontierHaar.bathLift a H).submatrix e e).trace :=
      (Matrix.trace_submatrix_equiv e _).symm
    _ = _ := by rw [← Matrix.submatrix_mul_equiv _ _ e e e, hObs, Matrix.trace_partialTraceLeft_mul]

omit [DecidableEq I] in
/-- Each joint output block is formed by applying the same Gaussian row
contraction to the corresponding fixed spectator block of the input. -/
theorem deletionJointOutput_block {S : Type*} [Fintype S] [DecidableEq S]
    (X : Matrix (I × S) (I × S) ℂ) (g : Sample (Fin k × I)) (s t : S) :
    (deletionJointOutput X g).submatrix (fun r => (r, s)) (fun r => (r, t)) =
      deletionRowOutput (fun i j => X (i, s) (j, t)) g := by
  classical
  ext r q
  simp only [deletionJointOutput, deletionJointOutputFromRows, deletionRowOutput, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_one, mul_zero, Complex.star_def, apply_ite,
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The projected matrix numerator for an actual joint input. `X` is the
insertion on the fresh and spectator registers, and the denominator is the
trace of the joint output from the positive input `T` on the same sample. -/
theorem deletion_matrix_five_joint_integral {S : Type*} [Fintype S] [DecidableEq S] {a o : ℕ}
    (ho : 0 < o) (hk : 2 < a * 5 ^ o) (X T : Matrix (I × S) (I × S) ℂ)
    (hT : T.PosSemidef) (hTrace : T.trace = 1) :
    let k := a * 5 ^ o
    let H := fun j : Fin o → FrontierFiveBasis.Direction =>
      FrontierHaar.bathLift a (FrontierFiveBasis.numberedObservable j)
    let f := fun g : Sample (Fin k × I) =>
      ∑ q : (Fin o → FrontierFiveBasis.Direction) × (S × S),
        let block := (deletionJointOutput X g).submatrix (fun r => (r, q.2.1)) (fun r => (r, q.2.2))
        Complex.normSq ((block * H q.1).trace / ((deletionJointOutput T g).trace.re : ℂ))
    Integrable f (law (Fin k × I)) ∧ (∫ g, f g ∂law (Fin k × I)) ≤
      (((k : ℝ) ^ 2 / (((k : ℝ) - 1) * ((k : ℝ) - 2))) * (1 - 1 / 25) ^ o / (a : ℝ)) * ‖X‖ ^ 2 := by
  intro k H f
  have hTraceP : (Matrix.partialTraceRight T).trace = 1 := by rw [Matrix.trace_partialTraceRight, hTrace]
  have hNorm : (∑ q : S × S, ∑ j : I × I, Complex.normSq (X (j.1, q.1) (j.2, q.2))) = ‖X‖ ^ 2 := by
    calc
      _ = ∑ r : (I × S) × (I × S), Complex.normSq (X r.1 r.2) := by
        calc
          _ = ∑ q : (S × S) × (I × I), Complex.normSq (X (q.2.1, q.1.1) (q.2.2, q.1.2)) :=
            (Fintype.sum_prod_type (fun q : (S × S) × (I × I) =>
              Complex.normSq (X (q.2.1, q.1.1) (q.2.2, q.1.2)))).symm
          _ = _ := by
            let e := (Equiv.prodComm (S × S) (I × I)).trans (Equiv.prodProdProdComm I I S S)
            exact Fintype.sum_equiv e _ _ fun _ => rfl
      _ = _ := by
        rw [Fintype.sum_prod_type (fun r : (I × S) × (I × S) => Complex.normSq (X r.1 r.2))]
        simp only [Complex.normSq_eq_norm_sq]
        rw [Finset.sum_comm, ← Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq,
          Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  have h := deletion_matrix_five_integral ho hk (fun (q : S × S) i j => X (i, q.1) (j, q.2))
    (Matrix.partialTraceRight T) hT.partialTraceRight hTraceP
  simpa only [f, H, deletionJointOutput_block, deletionJointOutput_trace, gaussianProbeTrace, hNorm] using h

end PEPSProofs
