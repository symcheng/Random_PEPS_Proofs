import PEPSProofs.CheckerboardSignedHaarPrice

/-! Change the fresh basis in the common physical-block readout. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder ENNReal Kronecker
noncomputable section

namespace PEPSProofs.ReadoutBorn

open scoped NNReal
open FrontierHaar (BoundaryIndex BoundarySample BoundaryDirection boundaryHaar boundaryFactor)

variable {I : Type*} [Fintype I] [DecidableEq I] {D p k : ℕ} [NeZero k]
variable (es : List (FrontierHaar.Endpoint D))

open FrontierParseval (readRight)

omit [NeZero k] in
theorem cbSigned_price_basis (U : unitaryGroup I ℂ)
    (A : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ) :
    cbSigned_price es k (partialTraceRight (checkerboardSignedSpectatorBasisInput U A))
      (checkerboardSignedSpectatorBasisInput U A) =
    cbSigned_price es k (partialTraceRight A) A := by
  have h := checkerboardSignedSpectatorBasisInput_readRight_frobenius U A
  have hm := h 1
  simp only [FrontierParseval.readRight_one] at hm
  simp only [cbSigned_price, hm, checkerboardSpectatorCoefficient_eq_readRight, h]

/-- Use exactly the root rotation that diagonalizes the joint denominator,
including the unselected physical outcomes. -/
theorem cbSigned_numerator_basis (U : Fin p → unitaryGroup I ℂ) (r : Fin p)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (W : BoundarySample es) (g : Sample (Fin p × (Fin k × I))) :
    let A' := checkerboardSignedSpectatorBasisInput (U r) A
    let B' := checkerboardSignedSpectatorBasisInput (U r) B
    cbSigned_numerator es (partialTraceRight A) A B W (closedRowBlock r g) =
      cbSigned_numerator es (partialTraceRight A') A' B' W
        (checkerboardSignedSpectralBlock r (checkerboardRootRotation k U g)) := by
  intro A' B'
  let v := checkerboardSignedSpectralBlock r (checkerboardRootRotation k U g)
  have ht : deletionRowOutput (partialTraceRight A') v =
      deletionRowOutput (partialTraceRight A) (closedRowBlock r g) :=
    checkerboardSignedSpectralBlock_partialTrace_transport U r A g
  have he (T : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
      (a : BoundaryDirection es) :
      deletionRowOutput (checkerboardSpectatorCoefficient es
        (checkerboardSignedSpectatorBasisInput (U r) T) W a) v =
        deletionRowOutput (checkerboardSpectatorCoefficient es T W a) (closedRowBlock r g) :=
    checkerboardSignedSpectralBlock_readRight_transport U r T _ g
  change _ = cbSigned_numerator es (partialTraceRight A') A' B' W v
  simp only [cbSigned_numerator, cbSigned_cubic, ht, A', B', he]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  {W : Ξ → BoundarySample es}

set_option maxHeartbeats 850000 in
theorem cbSigned_block_inverse (hW : MeasurePreserving W ρ (boundaryHaar es)) (hk : 4 ≤ k)
    (r : Fin p) {n : Ξ × Ω → ℝ} {z z₀ z' : Ω → ℝ} (hmn : Measurable n)
    (hmz : Measurable z) (hmz₀ : Measurable z₀) (hmz' : Measurable z') (hz' : Integrable z' ν)
    (hPos : ∀ᵐ ω ∂ν, 0 < z ω ∧ 0 < z₀ ω ∧ 0 < z' ω)
    (hInt : Integrable (fun q ↦ n q / (z q.2 * z₀ q.2 * z' q.2)) (ρ.prod ν))
    (hMass : (∫⁻ ω, ENNReal.ofReal ((z ω * z₀ ω)⁻¹) ∂ν) ≠ ∞)
    (A B : Matrix (I × BoundaryIndex es) (I × BoundaryIndex es) ℂ)
    (hA : (partialTraceRight A).IsHermitian) (htr : A.trace = 0) (hB : B.PosSemidef)
    (g : Ω → Sample (Fin k × I)) (hRef : ∀ ω, z' ω = (deletionRowOutput (partialTraceRight B) (g ω)).trace.re)
    (hn : ∀ q, n q = cbSigned_numerator es (partialTraceRight A) A B (W q.1) (g q.2))
    (hRay : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      ∃ (P : Ω → Sample (Fin p × (Fin k × I))) (T : Fin p → Matrix I I ℂ),
        MeasurePreserving P ν (law (Fin p × (Fin k × I))) ∧
        (∀ ω, g ω = closedRowBlock r (P ω)) ∧
        (∀ v, (T v).PosSemidef) ∧ 0 < (T r).trace.re ∧
        ∀ ω, checkerboardLaplaceRayReadout z z₀ z' s u ω =
          ∑ v, gaussianProbeTrace (T v) (closedRowBlock v (P ω))) :
    |∫ q, n q / (z q.2 * z₀ q.2 * z' q.2) ∂ρ.prod ν| ≤
      cbSigned_price es k (partialTraceRight A) A * (373 / 100) * ∫ ω, (z ω * z₀ ω)⁻¹ ∂ν := by
  refine cbSigned_haar_inverse es I hW hk r hmn hmz hmz₀ hmz' hz' hPos hInt hMass
    (cbSigned_price_nonneg es _ _) ?_
  intro s hs u hu Y
  obtain ⟨P, T, hP, hg, hT, hr, he⟩ := hRay s hs u hu
  let U (v : Fin p) := (hT v).isHermitian.eigenvectorUnitary
  let w (v : Fin p) (i : I) := (k : ℝ)⁻¹ * (hT v).isHermitian.eigenvalues i
  let A' := checkerboardSignedSpectatorBasisInput (U r) A
  let B' := checkerboardSignedSpectatorBasisInput (U r) B
  let Δ := partialTraceRight A'
  obtain ⟨hR, _, hY⟩ := checkerboardRootRay_rotate (k := k) T hT
  obtain ⟨i, hi⟩ := checkerboard_positiveEigenvalue_of_pos_trace (hT r) hr
  have hΔ : Δ.IsHermitian := by
    unfold Δ A'
    rw [checkerboardSignedSpectatorBasisInput_partialTrace]
    apply Matrix.IsHermitian.transpose
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.transpose.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have htr' : Δ.trace = 0 := by
    unfold Δ A'
    rw [trace_partialTraceRight, checkerboardSignedSpectatorBasisInput_trace, htr]
  refine ⟨w, checkerboardRootRotation k U ∘ P, Δ, A', B',
    fun v j ↦ mul_nonneg (by positivity) ((hT v).eigenvalues_nonneg j),
    ⟨i, mul_pos (by positivity) hi⟩, hR.comp hP,
    fun ω ↦ (he ω).trans (hY (P ω)), hΔ, htr',
    checkerboardSignedSpectatorBasisInput_posSemidef (U r) B hB,
    cbSigned_price_basis es (U r) A, ?_, ?_⟩
  · intro ω
    rw [hRef, hg]
    exact congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M.trace.re)
      (checkerboardSignedSpectralBlock_partialTrace_transport U r B (P ω)).symm
  intro q
  rw [hn, hg]
  exact cbSigned_numerator_basis es U r A B (W q.1) (P q.2)

end PEPSProofs.ReadoutBorn
