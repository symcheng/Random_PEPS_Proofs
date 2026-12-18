import PEPSProofs.CheckerboardCurveCenter

/-! Changing variables on the two physical blocks of the actual
reference trace. Only one of them carries the numerator. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder NNReal
noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {I : Type*} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}

def cbCurveBlock (U : Matrix I I ℂ) : Fin 2 → Matrix I I ℂ :=
  checkerboardRootRayBlocks 0 U U U 0 (1 - 0) 0

omit [Fintype I] [DecidableEq I] in
theorem cbCurve_block_psd (hU : U.PosSemidef) (s : Fin 2) : (cbCurveBlock U s).PosSemidef :=
  checkerboardRootRayBlocks_posSemidef 0 U U U hU hU hU (le_refl _) (by norm_num) (le_refl _) s

def cbCurveUnitary (hU : U.PosSemidef) (s : Fin 2) :=
  (cbCurve_block_psd hU s).isHermitian.eigenvectorUnitary

def cbCurveEigen (hU : U.PosSemidef) (s : Fin 2) (i : I) :=
  2 * (cbCurve_block_psd hU s).isHermitian.eigenvalues i

theorem cbCurve_block_spectrum (hU : U.PosSemidef) (hu : U.trace = 1) (s : Fin 2) :
    (∀ i, 0 ≤ cbCurveEigen hU s i) ∧ ∑ i, cbCurveEigen hU s i = 1 ∧
      ∑ i, cbCurveEigen hU s i ^ 2 = ‖U‖ ^ 2 := by
  have hb := cbCurve_block_psd hU s
  have he : cbCurveBlock U s = (2 : ℝ)⁻¹ • U := by
    simp [cbCurveBlock, checkerboardRootRayBlocks]
  refine ⟨fun i ↦ mul_nonneg (by norm_num) (hb.eigenvalues_nonneg i), ?_, ?_⟩
  · have ht := congrArg Complex.re hb.isHermitian.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at ht
    unfold cbCurveEigen
    rw [← Finset.mul_sum, ← ht, he, Matrix.trace_smul, hu]
    norm_num [Complex.real_smul]
  · have hp : ∑ i, hb.isHermitian.eigenvalues i ^ 2 = ‖cbCurveBlock U s‖ ^ 2 := by
      rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, hb.isHermitian.eq,
        ← pow_two, hb.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [cbCurveEigen, mul_pow, ← Finset.mul_sum]
    rw [hp, he, norm_smul]
    norm_num
    ring

theorem cbCurve_conjugate (E : unitaryGroup I ℂ) {S D : Matrix I I ℂ}
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0) :
    (cbWardConjugate E S).PosSemidef ∧ (cbWardConjugate E S).trace = 1 ∧
    (cbWardConjugate E D).IsHermitian ∧ (cbWardConjugate E D).trace = 0 := by
  refine ⟨(hS.transpose.conjTranspose_mul_mul_same E.val).transpose,
    (cbWard_conjugate_trace _ _).trans hs, ?_, (cbWard_conjugate_trace _ _).trans hd⟩
  apply Matrix.IsHermitian.transpose
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD.transpose.eq, Matrix.mul_assoc]

abbrev CbCurveDraw (I : Type*) [Fintype I] := Sample (Fin 2 × (Fin 6 × I))
abbrev CbCurveSpectralDraw (I : Type*) [Fintype I] := Sample (Fin 6 × (I × Fin 2))

def cbCurveChosen (s : Fin 2) (S D : Matrix I I ℂ) (g : CbCurveDraw I) :=
  cbCurveRows S D (closedRowBlock s g)

def cbCurveRotated (s : Fin 2) (E : Fin 2 → unitaryGroup I ℂ)
    (S D : Matrix I I ℂ) (g : CbCurveSpectralDraw I) :=
  cbCurveRows (cbWardConjugate (E s) S) (cbWardConjugate (E s) D)
    (checkerboardSignedSpectralBlock s g)

theorem cbCurve_rotate (s : Fin 2) (E : Fin 2 → unitaryGroup I ℂ)
    (S D : Matrix I I ℂ) (g : CbCurveDraw I) :
    cbCurveRotated s E S D (checkerboardRootRotation 6 E g) = cbCurveChosen s S D g := by
  have h : checkerboardSignedSpectralBlock s (checkerboardRootRotation 6 E g) =
      gaussianRotateRows 6 (E s) (closedRowBlock s g) :=
    checkerboardSignedSpectralBlock_rotate E s g
  rw [cbCurveRotated, h, cbCurveRows, cbWardConjugate, cbWardConjugate,
    checkerboardSignedRowOutput_rotate, checkerboardSignedRowOutput_rotate]
  rfl

def cbCurveShift (hU : U.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (q : I × Fin 2) : ℝ≥0 :=
  ⟨t * cbCurveSpectrum hU (0, q), mul_nonneg ht (mul_nonneg (by norm_num)
    ((cbCurve_block_psd hU q.2).eigenvalues_nonneg q.1))⟩

def cbCurveTransport (s : Fin 2) (hU : U.PosSemidef) (t : ℝ) (S : Matrix I I ℂ) :=
  checkerboardWhitenedInput (checkerboardRayCovariance (cbCurveEigen hU s) (t / 12))
    (cbWardConjugate (cbCurveUnitary hU s) S)

theorem cbCurve_scale (s : Fin 2) (hU : U.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (S D : Matrix I I ℂ) (g : CbCurveSpectralDraw I) :
    cbCurveRotated s (cbCurveUnitary hU) S D
      (deletionGaussianScale (fun q ↦ cbCurveShift hU ht q.2) g) =
    cbCurveRows (cbCurveTransport s hU t S) (cbCurveTransport s hU t D)
      (checkerboardSignedSpectralBlock s g) := by
  have he : (fun i ↦ (1 + (cbCurveShift hU ht (i, s) : ℝ))⁻¹) =
      checkerboardRayCovariance (cbCurveEigen hU s) (t / 12) := by
    funext i
    change (1 + t * ((6 : ℝ)⁻¹ * (cbCurve_block_psd hU s).isHermitian.eigenvalues i))⁻¹ =
      (1 + t / 12 * (2 * (cbCurve_block_psd hU s).isHermitian.eigenvalues i))⁻¹
    ring_nf
  rw [cbCurveRotated, checkerboardSignedSpectralBlock_scale (cbCurveShift hU ht), cbCurveRows,
    checkerboardSignedRowOutput_scale (fun i ↦ cbCurveShift hU ht (i,s)),
    checkerboardSignedRowOutput_scale (fun i ↦ cbCurveShift hU ht (i,s)), he]
  rfl

abbrev cbCurveLaw (I : Type*) [Fintype I] := law (Fin 2 × (Fin 6 × I))

def cbCurveReference (U : Matrix I I ℂ) (g : CbCurveDraw I) := cbWardRay 0 U U 0 g

theorem cbCurve_reference_rotation (hU : U.PosSemidef) :
    let R := checkerboardRootRotation 6 (cbCurveUnitary hU)
    MeasurePreserving R (cbCurveLaw I) (law (Fin 6 × (I × Fin 2))) ∧
    (∀ i, 0 ≤ cbCurveSpectrum hU i) ∧ ∀ g,
      cbCurveReference U g = checkerboardGaussianRayReadout (cbCurveSpectrum hU) (R g) := by
  exact checkerboardRootRay_rotate (k := 6) (cbCurveBlock U) (cbCurve_block_psd hU)

theorem cbCurve_tilt_transport (s : Fin 2) (hU : U.PosSemidef) (S D : Matrix I I ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, Real.exp (-(t * cbCurveReference U g)) * cbCurveChosen s S D g ∂cbCurveLaw I) =
      checkerboardGaussianRayNormalizer (cbCurveSpectrum hU) t *
        (∫ g, cbCurveRows (cbCurveTransport s hU t S)
          (cbCurveTransport s hU t D) g ∂law (Fin 6 × I)) := by
  obtain ⟨hR, he, hy⟩ := cbCurve_reference_rotation hU
  have hs := checkerboardSignedSpectralBlock_measurePreserving (I := I) (k := 6) s
  have hm : Measurable (cbCurveRotated s (cbCurveUnitary hU) S D) :=
    (measurable_cbCurveRows _ _).comp hs.measurable
  have h := checkerboardGraphSpectral_tilt_reindex hR _ he hy ht _ hm
  simp_rw [cbCurve_rotate] at h
  rw [h]
  congr 1
  let f := cbCurveRows (k := 6) (cbCurveTransport s hU t S) (cbCurveTransport s hU t D)
  have hf : Measurable f := measurable_cbCurveRows _ _
  have hx := integral_map hs.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map _ (law (Fin 6 × (I × Fin 2)))))
  rw [hs.map_eq] at hx
  refine Eq.trans ?_ hx.symm
  exact integral_congr_ae (ae_of_all _ (cbCurve_scale s hU ht S D))

theorem cbCurve_tilt_estimate (s : Fin 2) (hrow : CheckerboardCurveTraceOne I 6)
    (hU : U.PosSemidef) (hu : U.trace = 1) {S D : Matrix I I ℂ}
    (hS : S.PosSemidef) (hs : S.trace = 1) (hD : D.IsHermitian) (hd : D.trace = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, Real.exp (-(t * cbCurveReference U g)) * cbCurveChosen s S D g ∂cbCurveLaw I) ≤
      cbCurveDensity (‖S‖ ^ 2) hU t * ‖D‖ ^ 2 := by
  let E := cbCurveUnitary hU s
  obtain ⟨hp, h₁, hh, h₀⟩ := cbCurve_conjugate E hS hs hD hd
  obtain ⟨he, he₁, he₂⟩ := cbCurve_block_spectrum hU hu s
  have h := (cbCurve_scaled_rows hrow hU hu hp h₁ hh h₀ he he₁ he₂ ht).2
  rw [cbWard_conjugate_norm, cbWard_conjugate_norm] at h
  rw [cbCurve_tilt_transport s hU S D ht]
  exact h

theorem cbCurve_reference_ae (hU : U.PosSemidef) (hu : U.trace = 1) :
    Measurable (cbCurveReference U) ∧ ∀ᵐ g ∂cbCurveLaw I, 0 < cbCurveReference U g := by
  obtain ⟨hR, he, hy⟩ := cbCurve_reference_rotation hU
  obtain ⟨_, ht, hp⟩ := cbCurve_spectrum hU hu
  have h := checkerboardGaussianRayReadout_ae_pos he (cbWard_purity_pos _ ht hp).1
  rw [show cbCurveReference U = checkerboardGaussianRayReadout (cbCurveSpectrum hU) ∘
    checkerboardRootRotation 6 (cbCurveUnitary hU) from funext hy]
  refine ⟨Measurable.comp ?_ hR.measurable, hR.quasiMeasurePreserving.ae h⟩
  unfold checkerboardGaussianRayReadout
  simp only [coordinate_apply]
  fun_prop

end PEPSProofs.ReadoutBorn
