import PEPSProofs.LowCornerMixedTilt
import PEPSProofs.CheckerboardCurveGaussian

/-! Recover the exact inverse-square mass from the same Gaussian marginal
that appears in the signed cubic. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius NNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn
open FrontierHaar (Endpoint BoundaryIndex BoundaryDirection BoundarySample boundaryHaar)

variable {I : Type*} [Fintype I] [DecidableEq I] {D k : ℕ} [NeZero k]
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

namespace MixedSpectrum

variable (s : MixedSpectrum I k)
variable {g : Ω → Sample (Fin k × I)}

def read (x : Sample (Fin k × I)) := cbCurveRead (cbCurveDiag s.v) x

omit [NeZero k] in
theorem read_measurable : Measurable s.read := by
  exact cbSigned_measurable_trace _

omit [NeZero k] in
theorem diagonal_density :
    (cbCurveDiag s.v).PosSemidef ∧ (cbCurveDiag s.v).trace = 1 := by
  refine ⟨Matrix.PosSemidef.diagonal (fun i ↦ Complex.zero_le_real.mpr (s.nonneg i)), ?_⟩
  rw [cbCurveDiag, Matrix.trace_diagonal, ← Complex.ofReal_sum, s.total, Complex.ofReal_one]

omit [IsProbabilityMeasure ν] in
theorem reference_tilt (hg : MeasurePreserving g ν (law (Fin k × I))) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, Real.exp (-(s.read (g ω) * t)) * s.read (g ω) ∂ν) = s.Z t * s.b t := by
  let u (i : I) : ℝ≥0 := ⟨t * s.rate i, mul_nonneg ht (s.rate_nonneg i)⟩
  have he (ω : Ω) : s.read (g ω) = checkerboardGaussianRayReadout s.eigen (g ω) :=
    cbCurve_read_diagonal s.v (g ω)
  have h := checkerboardGraphSpectral_tilt_reindex hg s.eigen (fun r ↦ s.rate_nonneg r.2)
    he ht s.read s.read_measurable
  simp_rw [mul_comm (s.read (g _)) t]
  refine h.trans (congrArg (s.Z t * ·) ?_)
  change (∫ x, s.read (deletionGaussianScale (fun r ↦ u r.2) x) ∂law (Fin k × I)) = _
  simp only [read, cbCurveRead, checkerboardSignedRowOutput_scale u]
  rw [cbSigned_row_mean]
  change (checkerboardWhitenedInput (checkerboardRayCovariance s.rate t) (cbCurveDiag s.v)).trace.re = _
  rw [cbSigned_whitened_trace s.rate s.rate_nonneg _ ht]
  simp only [cbCurveDiag, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  rfl

theorem read_mass (hg : MeasurePreserving g ν (law (Fin k × I))) (hk : 4 < k) :
    IntegrableOn (fun t ↦ t ^ 2 * (s.Z t * s.b t)) (Ioi 0) ∧
      (∫ t in Ioi 0, t ^ 2 * (s.Z t * s.b t)) = 2 * ∫ ω, (s.read (g ω) ^ 2)⁻¹ ∂ν := by
  obtain ⟨hS, hs⟩ := s.diagonal_density
  let r (ω : Ω) := s.read (g ω)
  have hr : Measurable r := s.read_measurable.comp hg.measurable
  have hp : ∀ᵐ ω ∂ν, 0 < r ω := hg.quasiMeasurePreserving.ae (cbCurve_read_pos hk hS hs)
  have hi : Integrable (fun ω ↦ 1 / r ω ^ 2) ν :=
    hg.integrable_comp_of_integrable
      (cbCurve_ratio_lower hk hS hs (c := fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ memLp_const _) (by decide : 2 ≤ 3))
  have he : (fun ω ↦ r ω / r ω ^ (2 + 1)) =ᵐ[ν] fun ω ↦ (r ω ^ 2)⁻¹ := by
    filter_upwards [hp] with ω hω
    field_simp
  have hi' : Integrable (fun ω ↦ r ω / r ω ^ (2 + 1)) ν :=
    (show Integrable (fun ω ↦ (r ω ^ 2)⁻¹) ν by simpa only [one_div] using hi).congr he.symm
  obtain ⟨hfi, hfe⟩ := cbCurve_laplace_fubini hr hr.aemeasurable hp 2 hi'
  have htilt : cbCurveLaplace ν r r 2 =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ t ^ 2 * (s.Z t * s.b t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact congrArg (t ^ 2 * ·) (s.reference_tilt hg (mem_Ioi.mp ht).le)
  refine ⟨hfi.congr htilt, ?_⟩
  rw [← integral_congr_ae htilt, hfe, integral_congr_ae he]
  norm_num [Nat.factorial, r]

variable (es : List (Endpoint D))
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  {V : Ξ → BoundarySample es}

/-- The two Laplace integrals both carry the factor `2!`. Cancelling that
common factor leaves the actual inverse-square mass of the marginal. -/
theorem spectral_inverse (hV : MeasurePreserving V ρ (boundaryHaar es))
    (hg : MeasurePreserving g ν (law (Fin k × I))) (hk : 4 < k)
    (E : Matrix I I ℂ) (A B : Joint es I)
    (hE : E.IsHermitian) (htr : E.trace = 0) (hB : B.PosSemidef)
    (hmarg : partialTraceRight B = cbCurveDiag s.v)
    (hi : Integrable (fun q ↦ cbSigned_numerator es E A B (V q.1) (g q.2) /
      s.read (g q.2) ^ 3) (ρ.prod ν)) :
    |∫ q, cbSigned_numerator es E A B (V q.1) (g q.2) / s.read (g q.2) ^ 3 ∂ρ.prod ν| ≤
      cbSigned_price es k E A * (7 / 6) * ∫ ω, (s.read (g ω) ^ 2)⁻¹ ∂ν := by
  let n (q : Ξ × Ω) := cbSigned_numerator es E A B (V q.1) (g q.2)
  let z (ω : Ω) := s.read (g ω)
  let r (q : Ξ × Ω) := z q.2
  have hm : Measurable r := (s.read_measurable.comp hg.measurable).comp measurable_snd
  have hz (ω : Ω) : z ω = checkerboardGaussianRayReadout s.eigen (g ω) :=
    cbCurve_read_diagonal s.v (g ω)
  have hp : ∀ᵐ ω ∂ν, 0 < z ω := hg.quasiMeasurePreserving.ae
    (cbCurve_read_pos hk s.diagonal_density.1 s.diagonal_density.2)
  have hp' : ∀ᵐ q ∂ρ.prod ν, 0 < r q := Measure.quasiMeasurePreserving_snd.ae hp
  have hn : AEMeasurable n (ρ.prod ν) := mixed_numerator_measurable hm hp' hi
  obtain ⟨hf, he⟩ := cbCurve_laplace_fubini hm hn hp' 2 hi
  obtain ⟨hM, heM⟩ := s.read_mass hg hk
  have h := s.integral_bound (by omega : 4 ≤ k) (perturbationDiag E) (meanCharge es k A B)
    (K := cbSigned_price es k E A * (7 / 6)) hf hM (fun t ht ↦ by
      rw [cbCurveLaplace]
      change |t ^ 2 * (∫ q, Real.exp (-(z q.2 * t)) *
        cbSigned_numerator es E A B (V q.1) (g q.2) ∂ρ.prod ν) - _| ≤ _
      rw [s.haar_tilt es hV hg hz hp E A B hE htr hi ht]
      exact s.wickTerm_bound es E A B hE htr hB hmarg ht.le)
  rw [he, heM, abs_mul] at h
  norm_num [Nat.factorial] at h
  change |∫ q, n q / r q ^ 3 ∂ρ.prod ν| ≤ _
  linarith only [h]

end MixedSpectrum

end PEPSProofs.LowCorner
