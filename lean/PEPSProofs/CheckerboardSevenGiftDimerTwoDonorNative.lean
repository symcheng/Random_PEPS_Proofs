import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientNative

/-! Exact Gaussian compression for a dimer with two independently
donated rank-two covariances and a retained white covariance. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem normalize_kronecker {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceNormalized (A ⊗ₖ B) = traceNormalized A ⊗ₖ traceNormalized B := by
  have hAi := (Complex.nonneg_iff.mp hA.trace_nonneg).2
  have hBi := (Complex.nonneg_iff.mp hB.trace_nonneg).2
  unfold traceNormalized
  rw [Matrix.trace_kronecker, Complex.mul_re, ← hAi, ← hBi, zero_mul, sub_zero, _root_.mul_inv_rev]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.smul_apply, Matrix.kronecker_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Keep the white covariance fixed while compressing both native
donated legs to their two-dimensional opposite Grams. -/
theorem nativeDimer_twoDonor_conditional_lintegral {D : ℕ} (hD : 2 ≤ D) (a : ℕ)
    (τ : Matrix (Fin D) (Fin D) ℂ) (hτ : τ.PosSemidef) (hTrace : τ.trace = 1)
    (y₁ y₂ : Sample (Fin 2 × Fin D)) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (gaussianProbeTrace (τ ⊗ₖ (donorDensity y₁ ⊗ₖ donorDensity y₂)) x)
      ∂law (Fin a × (Fin D × (Fin D × Fin D)))) =
      ∫⁻ x, f (gaussianProbeTrace (τ ⊗ₖ
        (normalizedGaussianWishart (oppositeDonorSample D y₁) ⊗ₖ
          normalizedGaussianWishart (oppositeDonorSample D y₂))) x)
        ∂law (Fin a × (Fin D × (Fin 2 × Fin 2))) := by
  let C := CFC.sqrt τ
  let B₁ := donorMatrix y₁
  let B₂ := donorMatrix y₂
  let e : Fin 2 ↪ Fin D := ⟨Fin.castLE hD, fun i j h ↦ Fin.ext (congrArg (fun z : Fin D ↦ z.val) h)⟩
  have hC : Cᴴ = C := (CFC.sqrt_nonneg τ).posSemidef.isHermitian.eq
  have hCC : C * C = τ := by simpa only [C, pow_two] using CFC.sq_sqrt τ hτ.nonneg
  have hτ₁ : traceNormalized τ = τ := by
    simp only [traceNormalized, hTrace, Complex.one_re, inv_one, one_smul]
  have h := compress_donor_probe_lintegral a ((Function.Embedding.refl (Fin D)).prodMap (e.prodMap e))
    (C ⊗ₖ (B₁ ⊗ₖ B₂)) f hf
  have hBD (B : Matrix (Fin D) (Fin 2) ℂ) := Matrix.posSemidef_self_mul_conjTranspose B
  have hBO (B : Matrix (Fin D) (Fin 2) ℂ) := Matrix.posSemidef_conjTranspose_mul_self B
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hC, hCC,
    normalize_kronecker hτ ((hBD B₁).kronecker (hBD B₂)),
    normalize_kronecker hτ ((hBO B₁).kronecker (hBO B₂)),
    normalize_kronecker (hBD B₁) (hBD B₂), normalize_kronecker (hBO B₁) (hBO B₂), hτ₁] at h
  rw [donor_opposite_gram_eq_wishart (by omega : 0 < D), donor_opposite_gram_eq_wishart (by omega : 0 < D)] at h
  exact h

#print axioms nativeDimer_twoDonor_conditional_lintegral

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
