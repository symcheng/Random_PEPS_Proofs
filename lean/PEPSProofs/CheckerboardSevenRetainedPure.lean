import QICLean.Channel.PartialTrace
import PEPSProofs.ReadoutDeletionEightRadial
import PEPSProofs.CheckerboardSevenGiftMoments

/-! The virtual marginal of a Haar-rotated retained vector with two physical rows. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D : ℕ}

/-- The physical row is the first index, as in the native donor sample. -/
abbrev Leg (D : ℕ) := Fin 2 × Fin D

def projector {I : Type*} (v : EuclideanSpace ℂ I) : Matrix I I ℂ :=
  vecMulVec v.ofLp (star v.ofLp)

def marginal (v : EuclideanSpace ℂ (Leg D)) : Matrix (Fin D) (Fin D) ℂ :=
  traceNormalized (partialTraceLeft (projector v))

theorem marginal_unit {v : EuclideanSpace ℂ (Leg D)} (hv : ‖v‖ = 1) :
    marginal v = partialTraceLeft (projector v) := by
  unfold marginal traceNormalized
  rw [trace_partialTraceLeft, projector, trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hv]
  simp

theorem marginal_smul (r : ℝ) (hr : 0 < r) (v : EuclideanSpace ℂ (Leg D)) :
    marginal (r • v) = marginal v := by
  have h : partialTraceLeft (projector (r • v)) =
      (r * r) • partialTraceLeft (projector v) := by
    ext i j
    simp only [partialTraceLeft_apply, projector, WithLp.ofLp_smul, vecMulVec_apply,
      Pi.smul_apply, Pi.star_apply, Matrix.smul_apply, Finset.smul_sum, Complex.real_smul,
      star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  unfold marginal traceNormalized
  rw [h, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_smul,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (mul_pos hr hr).ne', mul_one]

theorem marginal_sample (y : Sample (Leg D)) :
    marginal (sampleEquiv y) = donorDensity y := by
  rw [← marginal_smul (Real.sqrt 2)⁻¹ (by positivity)]
  unfold marginal donorDensity
  congr 1
  ext i j
  have hc (p : Leg D) : coordinate p y = ((Real.sqrt 2)⁻¹ • sampleEquiv y).ofLp p := by
    simpa [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul] using congrFun (coordinate_eq y) p
  simp only [partialTraceLeft_apply, projector, vecMulVec_apply, Pi.star_apply,
    mul_apply, conjTranspose_apply, donorMatrix, hc]

theorem continuous_partial {I J : Type*} [Fintype I] :
    Continuous (partialTraceLeft : Matrix (I × J) (I × J) ℂ → Matrix J J ℂ) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [partialTraceLeft_apply]
  fun_prop

theorem measurable_marginal : Measurable (marginal (D := D)) := by
  have hp : Continuous (projector (I := Leg D)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [projector, vecMulVec_apply, Pi.star_apply]
    fun_prop
  have hm := continuous_partial.comp hp
  have ht : Continuous (fun v : EuclideanSpace ℂ (Leg D) ↦
      (partialTraceLeft (projector v)).trace.re) := by
    unfold Matrix.trace Matrix.diag
    fun_prop
  exact ht.measurable.inv.smul hm.measurable

/-- No spectral choices enter this equality. It holds for every fixed
unit vector, even when a larger density has degenerate eigenvalues. -/
theorem haar_pure {v : EuclideanSpace ℂ (Leg D)} (hv : ‖v‖ = 1)
    {f : Matrix (Fin D) (Fin D) ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f (partialTraceLeft (projector (starAction U v))) ∂unitaryHaar (Leg D)) =
      ∫⁻ y, f (donorDensity y) ∂law (Leg D) := by
  have h : Measurable (fun z ↦ f (marginal z)) := hf.comp (measurable_marginal (D := D))
  calc
    _ = ∫⁻ U, f (marginal (starAction U v)) ∂unitaryHaar (Leg D) := by
      apply lintegral_congr
      intro U
      rw [marginal_unit (by rw [(starAction U).norm_map, hv])]
    _ = ∫⁻ z, f (marginal z) ∂stdGaussian (EuclideanSpace ℂ (Leg D)) :=
      readoutHaar_angular_lintegral hv _ h fun r hr z ↦ congrArg f (marginal_smul r hr z)
    _ = _ := by
      rw [← law_map_sampleEquiv, lintegral_map h sampleEquiv.continuous.measurable]
      simp only [marginal_sample]

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
