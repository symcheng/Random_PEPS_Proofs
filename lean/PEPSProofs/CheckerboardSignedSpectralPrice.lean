import PEPSProofs.CheckerboardSignedRadial
import PEPSProofs.CheckerboardSignedRayTransport

/-! The signed price on the joint spectrum of the physical blocks. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open scoped NNReal
open FrontierHaar (BoundaryIndex BoundarySample BoundaryDirection boundaryHaar boundaryFactor)

variable {I : Type*} [Fintype I] [DecidableEq I] {D p k : ℕ} [NeZero k]
variable (es : List (FrontierHaar.Endpoint D))

theorem cbSigned_whitened_trace (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (A : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (checkerboardWhitenedInput (checkerboardRayCovariance d t) A).trace.re =
      checkerboardRayWhitenedTrace d (fun i ↦ (A i i).re) t := by
  let c := checkerboardRayCovariance d t
  have h (i : I) : (Real.sqrt (c i) : ℂ) * (Real.sqrt (c i) : ℂ) = c i := by
    have hc : 0 ≤ c i := inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (hd i)))
    exact_mod_cast Real.mul_self_sqrt hc
  rw [checkerboardRayWhitenedTrace_eq_trace]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, checkerboardWhitenedInput,
      Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm _ (A i i), mul_assoc, h i, mul_comm]

/-- The coefficient before the radial average. This keeps the actual
squared projection of the difference, averaged over the spectator Haar law. -/
def cbSigned_price (k : ℕ) (Δ : Matrix I I ℂ)
    (A : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) : ℝ :=
  (1 - ((k : ℝ) ^ 2)⁻¹) / k * Real.sqrt (frobeniusNormSq Δ) *
    (Real.sqrt (∫ U, ∑ a, frobeniusNormSq (checkerboardSpectatorCoefficient es A U a)
      ∂boundaryHaar es) * Real.sqrt (boundaryFactor es))

omit [DecidableEq I] in
theorem cbSigned_price_nonneg (Δ : Matrix I I ℂ)
    (A : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) :
    0 ≤ cbSigned_price es k Δ A := by
  have h₁ : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have h₂ : 0 ≤ 1 - ((k : ℝ) ^ 2)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ h₁))
  unfold cbSigned_price
  positivity

/-- Wick's formula at the covariance of the retained physical block. -/
theorem cbSigned_spectral_price (w : Fin p → I → ℝ) (hw : ∀ v i, 0 ≤ w v i)
    (s : Fin p) (Δ : Matrix I I ℂ) (hΔ : Δ.IsHermitian) (htrace : Δ.trace = 0)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) (hB : B.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    let e (q : Fin k × (I × Fin p)) := w q.2.2 q.2.1
    let Z := checkerboardGaussianRayNormalizer e
    let u (q : I × Fin p) : ℝ≥0 := ⟨t * w q.2 q.1, mul_nonneg ht (hw _ _)⟩
    let F := checkerboardSignedSpectralCubic (k := k) es u s Δ A B
    let b := checkerboardRayWhitenedTrace (w s) (fun i ↦ (partialTraceRight B i i).re)
    Integrable F (boundaryHaar es) ∧
      |Z t * (∫ U, F U ∂boundaryHaar es).re| ≤ cbSigned_price es k Δ A *
        Real.sqrt ((-t * deriv Z t / Z t) ^ 2 + 4) * (Z t * b t) := by
  intro e Z u F b
  let S := -t * deriv Z t / Z t
  let rows : Fin k × I ↪ Fin k × (I × Fin p) :=
    ⟨fun q ↦ (q.1, q.2, s), fun _ _ h ↦
      congrArg (fun q : Fin k × (I × Fin p) ↦ (q.1, q.2.1)) h⟩
  have hS := checkerboardRay_logDeriv_ge_selected_deficits e (w s) (fun q ↦ hw _ _)
    rows (fun _ ↦ rfl) ht
  obtain ⟨hi, hb⟩ := checkerboardSignedWick_spectralBlock_bound (k := k) es u s Δ hΔ htrace A B hB S hS
  have hZ : 0 ≤ Z t :=
    Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (mul_nonneg ht (hw _ _)))
  refine ⟨hi, ?_⟩
  rw [abs_mul, abs_of_nonneg hZ]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hb) hZ).trans_eq ?_
  have he : (checkerboardWhitenedInput (fun i ↦ (1 + (u (i, s) : ℝ))⁻¹)
      (partialTraceRight B)).trace.re = b t :=
    cbSigned_whitened_trace (w s) (hw s) _ ht
  rw [he]
  unfold cbSigned_price S
  ring

omit [DecidableEq I] in
theorem cbSigned_row_mean (A : Matrix I I ℂ) :
    (∫ g : Sample (Fin k × I), (deletionRowOutput A g).trace.re ∂law (Fin k × I)) = A.trace.re := by
  classical
  let H : Matrix (Fin k) (Fin k) ℂ := 1
  have h := deletion_tilted_quadratic_mean
    (deletionRowCoefficient (fun r : Fin k × Fin k ↦ H r.2 r.1) (fun q : I × I ↦ A q.1 q.2)) 0
  simp only [deletionRowOutput_pairing, H, Matrix.mul_one, deletionComplexTiltWeight, Pi.zero_apply,
    NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, add_zero, one_mul, Finset.prod_const_one,
    inv_one] at h
  refine h.trans ?_
  simp only [deletionRowCoefficient, Fintype.sum_prod_type, Fintype.card_fin, Matrix.one_apply_eq,
    one_mul, Complex.div_natCast_re, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k))]

omit [NeZero k] [DecidableEq I] in
theorem cbSigned_measurable_trace (A : Matrix I I ℂ) :
    Measurable (fun g : Sample (Fin k × I) ↦ (deletionRowOutput A g).trace.re) := by
  suffices Measurable (fun g : Sample (Fin k × I) ↦ (deletionRowOutput A g * 1).trace.re) by
    simpa only [Matrix.mul_one] using this
  simp only [← deletionRowOutput_pairing, deletionRawQuadratic, coordinate_apply]
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {R : Ω → Sample (Fin k × (I × Fin p))} {Y : Ω → ℝ}

/-- The normalized reference readout of the retained rows, integrated
against the tilt of all physical blocks. -/
theorem cbSigned_spectral_reference (w : Fin p → I → ℝ) (hw : ∀ v i, 0 ≤ w v i)
    (hR : MeasurePreserving R ν (law (Fin k × (I × Fin p))))
    (hY : ∀ ω, Y ω = checkerboardGaussianRayReadout (fun q ↦ w q.2.2 q.2.1) (R ω))
    (s : Fin p) (A : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let e (q : Fin k × (I × Fin p)) := w q.2.2 q.2.1
    (∫ ω, (deletionRowOutput A (checkerboardSignedSpectralBlock s (R ω))).trace.re *
      Real.exp (-(t * Y ω)) ∂ν) =
      checkerboardGaussianRayNormalizer e t *
        checkerboardRayWhitenedTrace (w s) (fun i ↦ (A i i).re) t := by
  intro e
  let u (q : I × Fin p) : ℝ≥0 := ⟨t * w q.2 q.1, mul_nonneg ht (hw _ _)⟩
  let P := checkerboardSignedSpectralBlock (k := k) (I := I) s
  have hP := checkerboardSignedSpectralBlock_measurePreserving (k := k) (I := I) s
  let f (g : Sample (Fin k × (I × Fin p))) := (deletionRowOutput A (P g)).trace.re
  have hf : Measurable f := (cbSigned_measurable_trace A).comp hP.measurable
  have H := checkerboardGraphSpectral_tilt_reindex hR e (fun _ ↦ hw _ _) hY ht f hf
  simp_rw [mul_comm _ (Real.exp _)]
  refine H.trans (congrArg (checkerboardGaussianRayNormalizer e t * ·) ?_)
  let B := checkerboardWhitenedInput (checkerboardRayCovariance (w s) t) A
  have hr (g : Sample (Fin k × (I × Fin p))) :
      f (deletionGaussianScale (fun q ↦ u q.2) g) = (deletionRowOutput B (P g)).trace.re := by
    unfold f P
    rw [checkerboardSignedSpectralBlock_scale, checkerboardSignedRowOutput_scale (fun i ↦ u (i, s))]
    rfl
  change (∫ g, f (deletionGaussianScale (fun q : Fin k × (I × Fin p) ↦ u q.2) g)
    ∂law (Fin k × (I × Fin p))) = _
  simp_rw [hr]
  rw [← cbSigned_whitened_trace (w s) (hw s) A ht, ← cbSigned_row_mean (k := k)]
  have hm := (cbSigned_measurable_trace (k := k) B).aestronglyMeasurable
    (μ := Measure.map P (law (Fin k × (I × Fin p))))
  simpa only [hP.map_eq, P] using (integral_map hP.aemeasurable hm).symm

/-- One spectator component of the numerator after the root Haar average. -/
def cbSigned_cubic (Δ A B : Matrix I I ℂ) (g : Sample (Fin k × I)) : ℂ :=
  (deletionRowOutput Δ g).trace *
    (Matrix.tracelessPart (deletionRowOutput A g) * Matrix.tracelessPart (deletionRowOutput B g)).trace

omit [DecidableEq I] in
theorem cbSigned_cubic_measurable (Δ A B : Matrix I I ℂ) :
    Measurable (cbSigned_cubic (k := k) Δ A B) := by
  unfold cbSigned_cubic
  simp only [Matrix.tracelessPart, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply, deletionRowOutput, deletionGaussianRows,
    Matrix.conjTranspose_apply, coordinate_apply]
  fun_prop

theorem cbSigned_scaled_cubic_integrable (s : Fin p) (u : I × Fin p → ℝ≥0)
    (Δ A B : Matrix I I ℂ) :
    Integrable (fun g ↦ cbSigned_cubic Δ A B (checkerboardSignedSpectralBlock s
      (deletionGaussianScale (fun q : Fin k × (I × Fin p) ↦ u q.2) g)))
        (law (Fin k × (I × Fin p))) := by
  let c (i : I) := (1 + (u (i, s) : ℝ))⁻¹
  let W := checkerboardWhitenedInput c
  have hP := checkerboardSignedSpectralBlock_measurePreserving (k := k) (I := I) s
  have hi := (checkerboard_signedWick_integrable_and_eq (k := k) (W Δ) (W A) (W B)).1
  simp only [cbSigned_cubic, checkerboardSignedSpectralBlock_scale,
    checkerboardSignedRowOutput_scale (fun i ↦ u (i, s))]
  exact hP.integrable_comp_of_integrable hi

def cbSigned_numerator (Δ : Matrix I I ℂ)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (U : BoundarySample es) (g : Sample (Fin k × I)) : ℝ :=
  (∑ a, cbSigned_cubic Δ (checkerboardSpectatorCoefficient es A U a)
    (checkerboardSpectatorCoefficient es B U a) g).re

omit [DecidableEq I] in
theorem cbSigned_numerator_measurable (Δ : Matrix I I ℂ)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (U : BoundarySample es) : Measurable (cbSigned_numerator (k := k) es Δ A B U) := by
  exact Complex.continuous_re.measurable.comp
    (Finset.measurable_fun_sum _ fun _ _ ↦ cbSigned_cubic_measurable _ _ _)

/-- The tilted real numerator is the real part of the complex Wick
sum. Integrability of the scaled cubic licenses both interchanges. -/
theorem cbSigned_numerator_tilt (w : Fin p → I → ℝ) (hw : ∀ v i, 0 ≤ w v i)
    (hR : MeasurePreserving R ν (law (Fin k × (I × Fin p))))
    (hY : ∀ ω, Y ω = checkerboardGaussianRayReadout (fun q ↦ w q.2.2 q.2.1) (R ω))
    (s : Fin p) (Δ : Matrix I I ℂ)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (U : BoundarySample es) {t : ℝ} (ht : 0 ≤ t) :
    let e (q : Fin k × (I × Fin p)) := w q.2.2 q.2.1
    let u (q : I × Fin p) : ℝ≥0 := ⟨t * w q.2 q.1, mul_nonneg ht (hw _ _)⟩
    (∫ ω, cbSigned_numerator es Δ A B U (checkerboardSignedSpectralBlock s (R ω)) *
      Real.exp (-(t * Y ω)) ∂ν) =
      checkerboardGaussianRayNormalizer e t *
        (checkerboardSignedSpectralCubic (k := k) es u s Δ A B U).re := by
  intro e u
  let J := Fin k × (I × Fin p)
  let P := checkerboardSignedSpectralBlock (k := k) (I := I) s
  let f := cbSigned_numerator es Δ A B U ∘ P
  have hf : Measurable f := (cbSigned_numerator_measurable es Δ A B U).comp
    (checkerboardSignedSpectralBlock_measurePreserving s).measurable
  have H := checkerboardGraphSpectral_tilt_reindex hR e (fun _ ↦ hw _ _) hY ht f hf
  simp_rw [mul_comm _ (Real.exp _)]
  refine H.trans (congrArg (checkerboardGaussianRayNormalizer e t * ·) ?_)
  let F (a : BoundaryDirection es) (g : Sample J) := cbSigned_cubic Δ
    (checkerboardSpectatorCoefficient es A U a) (checkerboardSpectatorCoefficient es B U a)
    (P (deletionGaussianScale (fun q : J ↦ u q.2) g))
  have hi (a) : Integrable (F a) (law J) :=
    cbSigned_scaled_cubic_integrable s u Δ _ _
  have hsum : Integrable (fun g ↦ ∑ a, F a g) (law J) := integrable_finsetSum _ fun a _ ↦ hi a
  change (∫ g, RCLike.re (∑ a, F a g) ∂law J) = (∑ a, ∫ g, F a g ∂law J).re
  rw [integral_re hsum, integral_finsetSum _ (fun a _ ↦ hi a)]
  rfl

end PEPSProofs.ReadoutBorn
