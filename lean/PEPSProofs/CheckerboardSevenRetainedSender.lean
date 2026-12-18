import PEPSProofs.CheckerboardSevenRetainedProbe

/-! From a contracted Gaussian white block to the one-gift singleton certificate. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian QICLean.HaarProjection
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained

/-- A sending block is specified before its Gaussian draw. Any
contraction and weight measurable in the complementary Gram are allowed. -/
structure Sender (D n : ℕ) (J : Type*) where
  coefficients : Bond n → Matrix (Fin n) J ℂ
  weight : Bond n → ℝ≥0∞
  meas_coeff : Measurable coefficients
  meas_weight : Measurable weight

variable {D n : ℕ} {J : Type*} [Fintype J]

def incoming (S : Sender D n J) (x : Draw D n) : Bond D :=
  partialTraceLeft (block (S.coefficients (dataGram x)) x)

def cost (S : Sender D n J) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Draw D n, S.weight (dataGram x) * readoutInverseEnergy r
    (block (S.coefficients (dataGram x)) x).trace.re ∂law (Fin n × Leg D)

theorem incoming_pos (S : Sender D n J) (x : Draw D n) :
    (incoming S x).PosSemidef :=
  (block_pos _ x).partialTraceLeft

theorem measurable_incoming (S : Sender D n J) : Measurable (incoming S) :=
  continuous_partial.measurable.comp (measurable_block S.meas_coeff)

theorem incoming_trace (S : Sender D n J) (x : Draw D n) :
    (incoming S x).trace =
      ((S.coefficients (dataGram x))ᴴ * dataGram x * S.coefficients (dataGram x)).trace := by
  rw [incoming, Matrix.trace_partialTraceLeft, block_trace]

theorem sender_bound (S : Sender D n J) {r : ℝ} (hr : 1 ≤ r)
    (E : Bond D →ₗ[ℝ] ℝ) (hE : ∀ M, M.PosSemidef → 0 ≤ E M) :
    (∫⁻ x, S.weight (dataGram x) * readoutInverseEnergy r (E (incoming S x))
      ∂law (Fin n × Leg D)) ≤
    cost S r * ∫⁻ y, readoutInverseEnergy r (E (donorDensity y)) ∂law (Leg D) :=
  factor_inverse hr S.meas_coeff S.meas_weight E hE

theorem measurable_one {a : ℕ} (r : ℝ) :
    Measurable (fun g : Sample (Fin a × Fin D) ↦
      ∫⁻ y, readoutInverseEnergy r (probe g (donorDensity y)) ∂law (Leg D)) := by
  have hm := (measurable_readoutInverseEnergy r).comp
    (measurable_probeTrace_joint (a := a) (A := donorDensity (D := D))
      (fun _ _ ↦ measurable_donor.eval_matrix))
  exact hm.lintegral_prod_left'

/-- Black singleton with a genuine incoming block. The two legal
one-gift row counts are 49 and 343. -/
theorem one_sender (S : Sender 7 n J) (i : Fin 3) (hi : i.val ≤ 1) :
    let b : CheckerboardSevenBlock := .inl i
    (∫⁻ g, ∫⁻ x, S.weight (dataGram x) * readoutInverseEnergy (8 / 3)
        (gaussianProbeTrace (incoming S x) g) ∂law (Fin n × Leg 7)
      ∂law (Fin b.rows × Fin 7)) ≤
    cost S (8 / 3) * ENNReal.ofReal (checkerboardSevenInverseEndpoint b 1 : ℝ) := by
  intro b
  refine (lintegral_mono fun g ↦
    sender_bound S (by norm_num : (1 : ℝ) ≤ 8 / 3) (probe g) (probe_pos g)).trans ?_
  rw [lintegral_const_mul _ (measurable_one _)]
  exact mul_le_mul_right (one_probe i hi) _

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained
