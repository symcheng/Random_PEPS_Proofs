import PEPSProofs.LowCornerMixedInverse

/-! Fixed-input signed cubic in the deletion estimate of the low-dimensional
pairs. The input is rotated once, and the same draw is used in all three
row outputs and in the normalizer. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn
open FrontierHaar (Endpoint BoundaryIndex BoundaryDirection BoundarySample boundaryHaar
  boundaryRotatedObservable)

variable {I : Type*} [Fintype I] [DecidableEq I] {D k : ℕ} (es : List (Endpoint D))

private theorem mixed_price_basis (U : unitaryGroup I ℂ) (E : Matrix I I ℂ) (A : Joint es I) :
    cbSigned_price es k (cbWardConjugate U E) (checkerboardSignedSpectatorBasisInput U A) =
      cbSigned_price es k E A := by
  have he : frobeniusNormSq (cbWardConjugate U E) = frobeniusNormSq E :=
    cbWard_conjugate_norm U E
  have ha (V : BoundarySample es) (a : BoundaryDirection es) :
      frobeniusNormSq (checkerboardSpectatorCoefficient es
        (checkerboardSignedSpectatorBasisInput U A) V a) =
      frobeniusNormSq (checkerboardSpectatorCoefficient es A V a) :=
    checkerboardSignedSpectatorBasisInput_readRight_frobenius U A (boundaryRotatedObservable es V a)
  simp only [cbSigned_price, he, ha]

private theorem mixed_numerator_basis [NeZero k] (U : unitaryGroup I ℂ) (E : Matrix I I ℂ)
    (A B : Joint es I) (V : BoundarySample es) (g : Sample (Fin k × I)) :
    cbSigned_numerator es (cbWardConjugate U E) (checkerboardSignedSpectatorBasisInput U A)
      (checkerboardSignedSpectatorBasisInput U B) V (gaussianRotateRows k U g) =
        cbSigned_numerator es E A B V g := by
  have he (T : Joint es I) (a : BoundaryDirection es) :
      deletionRowOutput (checkerboardSpectatorCoefficient es
        (checkerboardSignedSpectatorBasisInput U T) V a) (gaussianRotateRows k U g) =
      deletionRowOutput (checkerboardSpectatorCoefficient es T V a) g := by
    let F := boundaryRotatedObservable es V a
    change deletionRowOutput (FrontierParseval.readRight _ F) _ = _
    rw [checkerboardSignedSpectatorBasisInput_readRight, checkerboardSignedRowOutput_rotate]
    rfl
  simp only [cbSigned_numerator, cbSigned_cubic, cbWardConjugate, checkerboardSignedRowOutput_rotate, he]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  {V : Ξ → BoundarySample es} {g : Ω → Sample (Fin k × I)} [NeZero k]

/-- The signed mixed term in the fixed-input derivative before multiplication
by the factor two from the square and by the selected-row Haar factor.
The separate square estimates supply the absolute integrability hypothesis. -/
theorem mixed_haar_inverse (hV : MeasurePreserving V ρ (boundaryHaar es))
    (hg : MeasurePreserving g ν (law (Fin k × I))) (hk : 6 ≤ k)
    (σ E : Matrix I I ℂ) (A B : Joint es I)
    (hE : E.IsHermitian) (htr : E.trace = 0) (hB : B.PosSemidef) (hBtr : B.trace = 1)
    (hmarg : partialTraceRight B = σ)
    (hi : Integrable (fun q ↦ cbSigned_numerator es E A B (V q.1) (g q.2) /
      cbCurveRead σ (g q.2) ^ 3) (ρ.prod ν)) :
    |∫ q, cbSigned_numerator es E A B (V q.1) (g q.2) / cbCurveRead σ (g q.2) ^ 3 ∂ρ.prod ν| ≤
      cbSigned_price es k E A * (7 / 6) * ∫ ω, (cbCurveRead σ (g ω) ^ 2)⁻¹ ∂ν := by
  have hσ : σ.PosSemidef := hmarg ▸ hB.partialTraceRight
  have hσtr : σ.trace = 1 := by rw [← hmarg, Matrix.trace_partialTraceRight, hBtr]
  obtain ⟨U, hu⟩ := cbCurve_eigenbasis hσ
  let s : MixedSpectrum I k := ⟨hσ.isHermitian.eigenvalues, hσ.eigenvalues_nonneg, by
    have he := congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues
    simpa [hσtr, Complex.re_sum] using he.symm⟩
  let R := gaussianRotateRows k U ∘ g
  let X := cbWardConjugate U E
  let A' := checkerboardSignedSpectatorBasisInput U A
  let B' := checkerboardSignedSpectatorBasisInput U B
  have hR : MeasurePreserving R ν (law (Fin k × I)) :=
    (gaussianRotateRows_measurePreserving k U).comp hg
  have hX := cbCurve_conjugate U hσ hσtr hE htr
  have hB' := checkerboardSignedSpectatorBasisInput_posSemidef U B hB
  have hσ' : partialTraceRight B' = cbCurveDiag s.v := by
    rw [show B' = checkerboardSignedSpectatorBasisInput U B from rfl,
      checkerboardSignedSpectatorBasisInput_partialTrace, hmarg]
    exact hu
  have hz (ω : Ω) : s.read (R ω) = cbCurveRead σ (g ω) := by
    change cbCurveRead (cbCurveDiag hσ.isHermitian.eigenvalues) (gaussianRotateRows k U (g ω)) = _
    rw [← hu, cbCurveRead, cbWardConjugate, checkerboardSignedRowOutput_rotate, cbCurveRead]
  have hn (ξ : Ξ) (ω : Ω) : cbSigned_numerator es X A' B' (V ξ) (R ω) =
      cbSigned_numerator es E A B (V ξ) (g ω) :=
    mixed_numerator_basis es U E A B _ _
  have hi' : Integrable (fun q ↦ cbSigned_numerator es X A' B' (V q.1) (R q.2) /
      s.read (R q.2) ^ 3) (ρ.prod ν) := by
    simp_rw [hn, hz]
    exact hi
  have h := s.spectral_inverse es hV hR (by omega) X A' B' hX.2.2.1 hX.2.2.2 hB' hσ' hi'
  have hp : cbSigned_price es k X A' = cbSigned_price es k E A := mixed_price_basis es U E A
  simpa only [hn, hz, hp] using h

end PEPSProofs.LowCorner
