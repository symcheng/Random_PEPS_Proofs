import QICLean.Algebra.MatrixSpectralDecomp
import PEPSProofs.ReadoutDeletionEightDimerJensen
import PEPSProofs.CheckerboardSevenRetainedPure

/-! Spectral splitting after rotation of the two retained physical rows. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

variable {D : ℕ}

abbrev State (D : ℕ) := Matrix (Leg D) (Leg D) ℂ
abbrev Bond (D : ℕ) := Matrix (Fin D) (Fin D) ℂ
abbrev Rotation (D : ℕ) := unitaryGroup (Leg D) ℂ

/-- Rotate only the factor that is kept, then trace out the physical row. -/
def output (U : Rotation D) (ρ : State D) : Bond D :=
  partialTraceLeft (U.valᴴ * ρ * U.val)

theorem continuous_output :
    Continuous (fun z : Rotation D × State D ↦ output z.1 z.2) := by
  apply continuous_partial.comp
  fun_prop

theorem output_pure (U : Rotation D) (v : EuclideanSpace ℂ (Leg D)) :
    output U (projector v) = partialTraceLeft (projector (starAction U v)) := by
  unfold output projector
  rw [ofLp_starAction, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

theorem output_pos (U : Rotation D) {ρ : State D} (hρ : ρ.PosSemidef) :
    (output U ρ).PosSemidef :=
  (hρ.conjTranspose_mul_mul_same U.val).partialTraceLeft

theorem spectral_weights {ρ : State D} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
  have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
  simpa [ht, Complex.re_sum] using h.symm

theorem output_spectral (U : Rotation D) {ρ : State D} (hρ : ρ.PosSemidef) :
    output U ρ = ∑ i, hρ.isHermitian.eigenvalues i •
      output U (projector (hρ.isHermitian.eigenvectorBasis i)) := by
  conv_lhs => rw [hρ.eq_sum_eigenvalue_smul_eigenprojector]
  unfold output
  rw [Matrix.mul_sum, Matrix.sum_mul]
  ext a b
  simp only [partialTraceLeft_apply, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, Finset.smul_sum, Complex.real_smul, smul_eq_mul]
  exact Finset.sum_comm

/-- The finite Jensen inequality needed for the retained space.
There is no continuity or finiteness requirement at a zero energy. -/
def ConvexTest (f : Bond D → ℝ≥0∞) : Prop :=
  ∀ (w : Leg D → ℝ) (X : Leg D → Bond D), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
    (∀ i, (X i).PosSemidef) →
    f (∑ i, w i • X i) ≤ ∑ i, ENNReal.ofReal (w i) * f (X i)

theorem inverse_convex {r : ℝ} (hr : 1 ≤ r) (E : Bond D →ₗ[ℝ] ℝ)
    (hE : ∀ M, M.PosSemidef → 0 ≤ E M) :
    ConvexTest (fun M ↦ readoutInverseEnergy r (E M)) := by
  intro w X hw hs hX
  simp only [map_sum, map_smul, smul_eq_mul]
  exact readoutInverseEnergy_finset_jensen hr w (fun i ↦ E (X i)) hw hs (fun i ↦ hE _ (hX i))

theorem output_jensen {ρ : State D} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {f : Bond D → ℝ≥0∞} (hf : ConvexTest f) (U : Rotation D) :
    f (output U ρ) ≤ ∑ i, ENNReal.ofReal (hρ.isHermitian.eigenvalues i) *
      f (output U (projector (hρ.isHermitian.eigenvectorBasis i))) := by
  conv_lhs => rw [output_spectral U hρ]
  exact hf _ _ hρ.eigenvalues_nonneg (spectral_weights hρ ht)
    (fun i ↦ output_pos U (posSemidef_vecMulVec_self_star _))

theorem haar_projector {v : EuclideanSpace ℂ (Leg D)} (hv : ‖v‖ = 1)
    {f : Bond D → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f (output U (projector v)) ∂unitaryHaar (Leg D)) =
      ∫⁻ y, f (donorDensity y) ∂law (Leg D) := by
  simp_rw [output_pure]
  exact haar_pure hv hf

/-- The spectrum is taken at one fixed state. Every unit eigenvector
gives the same independent Gaussian integral, so its weight disappears
after integration, even at repeated eigenvalues. -/
theorem haar_mixture {ρ : State D} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {f : Bond D → ℝ≥0∞} (hf : Measurable f) (hc : ConvexTest f) :
    (∫⁻ U, f (output U ρ) ∂unitaryHaar (Leg D)) ≤
      ∫⁻ y, f (donorDensity y) ∂law (Leg D) := by
  let v := hρ.isHermitian.eigenvectorBasis
  let w := hρ.isHermitian.eigenvalues
  have hM (i : Leg D) : Measurable (fun U : Rotation D ↦ f (output U (projector (v i)))) :=
    hf.comp (continuous_output.comp (continuous_id.prodMk continuous_const)).measurable
  have hv (i : Leg D) : ‖v i‖ = 1 := v.orthonormal.1 i
  have hs : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hρ.eigenvalues_nonneg i),
      show ∑ i, w i = 1 from spectral_weights hρ ht, ENNReal.ofReal_one]
  refine (lintegral_mono (output_jensen hρ ht hc)).trans_eq ?_
  change (∫⁻ U, ∑ i, ENNReal.ofReal (w i) * f (output U (projector (v i)))
      ∂unitaryHaar (Leg D)) = _
  rw [lintegral_finsetSum (f := fun i U ↦ ENNReal.ofReal (w i) * f (output U (projector (v i))))
    Finset.univ (fun i _ ↦ measurable_const.mul (hM i))]
  simp_rw [lintegral_const_mul _ (hM _), haar_projector (hv _) hf]
  rw [← Finset.sum_mul, hs, one_mul]

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
