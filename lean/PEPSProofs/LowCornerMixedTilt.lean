import PEPSProofs.LowCornerMixedWick

/-! The joint Gaussian and Haar expectation on a fixed low-corner spectral ray. -/

open Matrix MeasureTheory Set QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix Matrix.Norms.Frobenius NNReal
noncomputable section

namespace PEPSProofs.LowCorner

open ReadoutBorn
open FrontierHaar (Endpoint BoundaryIndex BoundaryDirection BoundarySample boundaryHaar)

variable {I : Type*} [Fintype I] [DecidableEq I] {D k : ℕ} [NeZero k]
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem mixed_numerator_measurable {n z : Ω → ℝ} (hm : Measurable z)
    (hp : ∀ᵐ x ∂ν, 0 < z x) (hi : Integrable (fun x ↦ n x / z x ^ 3) ν) :
    AEMeasurable n ν := by
  refine (hi.aemeasurable.mul (hm.pow_const 3).aemeasurable).congr ?_
  filter_upwards [hp] with x hx
  exact div_mul_cancel₀ _ (pow_ne_zero 3 hx.ne')

omit [IsProbabilityMeasure ν] in
private theorem tilt_integrable {n z : Ω → ℝ} (hm : Measurable z)
    (hp : ∀ᵐ x ∂ν, 0 < z x) (hi : Integrable (fun x ↦ n x / z x ^ 3) ν)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ Real.exp (-(z x * t)) * n x) ν := by
  have hn := mixed_numerator_measurable hm hp hi
  refine (hi.div_const ((t / 3) ^ 3)).mono
    (((hm.mul_const t).neg.exp.aemeasurable.mul hn).aestronglyMeasurable) ?_
  filter_upwards [hp] with x hx
  have h : z x ^ 3 * (t / 3) ^ 3 ≤ Real.exp (z x * t) := by
    rw [← mul_pow]
    have he : z x * (t / 3) ≤ Real.exp (z x * (t / 3)) := by
      linarith only [Real.add_one_le_exp (z x * (t / 3))]
    refine (pow_le_pow_left₀ (by positivity) he 3).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_neg,
    mul_comm, ← div_eq_mul_inv, norm_div, norm_div, Real.norm_of_nonneg (pow_nonneg hx.le _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (t / 3) ^ 3), div_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h

namespace MixedSpectrum

variable (s : MixedSpectrum I k) (es : List (Endpoint D))
variable {g : Ω → Sample (Fin k × I)} {z : Ω → ℝ}

omit [IsProbabilityMeasure ν] in
theorem numerator_tilt (hg : MeasurePreserving g ν (law (Fin k × I)))
    (hz : ∀ ω, z ω = checkerboardGaussianRayReadout s.eigen (g ω))
    (E : Matrix I I ℂ) (A B : Joint es I) (U : BoundarySample es) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, Real.exp (-(z ω * t)) * cbSigned_numerator es E A B U (g ω) ∂ν) =
      s.Z t * s.wickTerm es t E A B U := by
  let u (i : I) : ℝ≥0 := ⟨t * s.rate i, mul_nonneg ht (s.rate_nonneg i)⟩
  have h := checkerboardGraphSpectral_tilt_reindex hg s.eigen (fun r ↦ s.rate_nonneg r.2)
    hz ht (cbSigned_numerator es E A B U) (cbSigned_numerator_measurable es E A B U)
  simp_rw [mul_comm (z _) t]
  refine h.trans (congrArg (s.Z t * ·) ?_)
  let X := checkerboardSpectatorCoefficient es A U
  let Y := checkerboardSpectatorCoefficient es B U
  let F (a : BoundaryDirection es) := cbSigned_cubic (k := k) (s.W t E) (s.W t (X a)) (s.W t (Y a))
  have hi (a : BoundaryDirection es) : Integrable (F a) (law (Fin k × I)) :=
    (checkerboard_signedWick_integrable_and_eq (s.W t E) (s.W t (X a)) (s.W t (Y a))).1
  change (∫ x, cbSigned_numerator es E A B U
    (deletionGaussianScale (fun r ↦ u r.2) x) ∂law (Fin k × I)) = _
  simp only [cbSigned_numerator, cbSigned_cubic, checkerboardSignedRowOutput_scale u]
  change (∫ x, RCLike.re (∑ a, F a x) ∂law (Fin k × I)) = ∑ a, (∫ x, F a x ∂law (Fin k × I)).re
  rw [integral_re (integrable_finsetSum _ fun a _ ↦ hi a), integral_finsetSum _ (fun a _ ↦ hi a)]
  change (∑ a, ∫ x, F a x ∂law (Fin k × I)).re = _
  rw [Complex.re_sum]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  {V : Ξ → BoundarySample es}

theorem haar_tilt (hV : MeasurePreserving V ρ (boundaryHaar es))
    (hg : MeasurePreserving g ν (law (Fin k × I)))
    (hz : ∀ ω, z ω = checkerboardGaussianRayReadout s.eigen (g ω))
    (hzp : ∀ᵐ ω ∂ν, 0 < z ω) (E : Matrix I I ℂ) (A B : Joint es I)
    (hE : E.IsHermitian) (htr : E.trace = 0)
    (hi : Integrable (fun q ↦ cbSigned_numerator es E A B (V q.1) (g q.2) / z q.2 ^ 3) (ρ.prod ν))
    {t : ℝ} (ht : 0 < t) :
    (∫ q, Real.exp (-(z q.2 * t)) * cbSigned_numerator es E A B (V q.1) (g q.2) ∂ρ.prod ν) =
      s.Z t * ∫ U, s.wickTerm es t E A B U ∂boundaryHaar es := by
  have hz' : Measurable z := by
    rw [funext hz]
    exact (checkerboardGaussianRayReadout_measurable s.eigen).comp hg.measurable
  have hp : ∀ᵐ q ∂ρ.prod ν, 0 < z q.2 := Measure.quasiMeasurePreserving_snd.ae hzp
  have hI := tilt_integrable (z := fun q : Ξ × Ω ↦ z q.2) (hz'.comp measurable_snd) hp hi ht
  have hw := (s.wickTerm_integral es E A B hE htr ht.le).1
  have hm : AEStronglyMeasurable (s.wickTerm es t E A B) (Measure.map V ρ) := by
    rw [hV.map_eq]
    exact hw.aestronglyMeasurable
  have he := integral_map hV.aemeasurable hm
  rw [hV.map_eq] at he
  rw [integral_prod _ hI, he, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ s.numerator_tilt es hg hz E A B (V ξ) ht.le)

end MixedSpectrum

end PEPSProofs.LowCorner
