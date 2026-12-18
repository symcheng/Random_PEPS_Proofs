import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientDonor
import PEPSProofs.CheckerboardSevenGiftDimerAverage
import PEPSProofs.ReadoutDeletionEightAngularRegularity

/-! The retained covariance alone gives an upper bound for an integer
inverse angular moment. After removing the gift by conditional
convexity, the opposite Gaussian end supplies the Beta comparison. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

theorem measurable_probeTrace_joint {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {a : ℕ}
    {A : Ω → Matrix I I ℂ} (hA : ∀ i j, Measurable (fun y ↦ A y i j)) :
    Measurable (fun z : Ω × Sample (Fin a × I) ↦ gaussianProbeTrace (A z.1) z.2) := by
  simp only [gaussianProbeTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Complex.continuous_re.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
    Finset.measurable_fun_sum _ fun j _ ↦
      ((hA i j).comp measurable_fst).mul ((measurable_dimerProbeMatrix_entry j i).comp measurable_snd))

private theorem recipientAngle_exchange {D a b : ℕ}
    (x : Sample (Fin a × Fin D)) (w : Sample (Fin b × Fin D)) :
    recipientAngle (normalizedGaussianWishart w) x = gaussianWishartAngular x w := by
  simp only [recipientAngle, gaussianWishartAngular, gaussianWishartNormalizedProbe,
    gaussianProbeTrace, Matrix.one_mul, normalizedGaussianWishart, Matrix.smul_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [Matrix.trace_mul_comm (gaussianProbeMatrix w) (gaussianProbeMatrix x)]
  ring

/-- The inverse radial moment of a unit-mean Gamma law with integer
shape, in Gamma-function form. -/
def integerInverseRadial (q p : ℕ) : ℝ :=
  (q : ℝ) ^ p * (Real.Gamma ((q : ℝ) - p) / Real.Gamma q)

private theorem integerInverseRadial_pos {q p : ℕ} (h : p < q) :
    0 < integerInverseRadial q p := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt h
  have hpq : (p : ℝ) < q := by exact_mod_cast h
  exact mul_pos (pow_pos hq _) (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hpq)) (Real.Gamma_pos_of_pos hq))

private theorem dimerInverseRadial_lintegral {I : Type*} [Fintype I] {a p : ℕ}
    (h : p < a * Fintype.card I) :
    (∫⁻ z : Sample (Fin a × I), ENNReal.ofReal (gaussianWishartRadial z ^ (-(p : ℝ)))
      ∂law (Fin a × I)) = ENNReal.ofReal (integerInverseRadial (a * Fintype.card I) p) := by
  have hShape : (p : ℝ) < (↑(a * Fintype.card I) : ℝ) := by exact_mod_cast h
  simpa only [integerInverseRadial, sub_eq_add_neg, neg_neg, Real.rpow_natCast] using
    gaussianWishartRadial_rpow_lintegral (I := I) (p := a) (s := -(p : ℝ))
      (Nat.zero_lt_of_lt h) (by linarith)

/-- Hold the white matrix and an arbitrary trace-one donated covariance
fixed. Dropping all donated columns at once leaves the angular overlap
with the two Gaussian ends exchanged. This also covers tensor products
of donations without identifying them with a single Wishart law. -/
theorem recipientAngle_inverse_exchange_conditional {a D b K p : ℕ}
    (ha : 0 < a) (hD : 0 < D) (hK : 0 < K) (hp : p < a * D)
    (w : Sample (Fin b × Fin D)) (hw : 0 < (gaussianProbeMatrix w).trace.re)
    (B : Matrix (Fin K) (Fin K) ℂ) (hB : B.PosSemidef) (hBt : B.trace = 1) :
    (∫⁻ x : Sample (Fin a × (Fin D × Fin K)),
      ENNReal.ofReal (recipientAngle (normalizedGaussianWishart w ⊗ₖ B) x ^ (-(p : ℝ)))
        ∂law (Fin a × (Fin D × Fin K))) ≤
      ENNReal.ofReal (integerInverseRadial (a * D) p / integerInverseRadial (a * (D * K)) p) *
        ∫⁻ z : Sample (Fin a × Fin D), ENNReal.ofReal (gaussianWishartAngular z w ^ (-(p : ℝ)))
          ∂law (Fin a × Fin D) := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have hFull : p < a * (D * K) :=
    hp.trans_le (Nat.mul_le_mul_left a (Nat.le_mul_of_pos_right D hK))
  have hA := normalizedGaussianWishart_posSemidef w
  have h := gaussianProbeTrace_kronecker_inverse_lintegral_le ha _ hA
    (normalizedGaussianWishart_trace w hw) B hB hBt p
  rw [recipientProbe_radial_angle_lintegral ha _ (hA.kronecker hB),
    recipientProbe_radial_angle_lintegral ha _ hA,
    dimerInverseRadial_lintegral (I := Fin D × Fin K) (by simpa using hFull),
    dimerInverseRadial_lintegral (I := Fin D) (by simpa using hp)] at h
  simp only [Fintype.card_prod, Fintype.card_fin, recipientAngle_exchange] at h
  have hr := integerInverseRadial_pos hFull
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc (ENNReal.ofReal (integerInverseRadial (a * (D * K)) p)),
    ← ENNReal.ofReal_mul hr.le, mul_comm (integerInverseRadial _ _),
    div_mul_cancel₀ _ hr.ne']
  exact h

/-- Conditional convexity removes a single positive donated covariance.
The remaining overlap can be bounded by the Beta comparison at the
opposite endpoint, at the cost of the ratio of the two radial factors. -/
theorem dimerSpectralAngle_inverse_exchange_le {a D b K c p : ℕ}
    (ha : 0 < a) (hD : 1 < D) (hK : 0 < K) (hc : 0 < c)
    (hp : p < a * D) (hb : p < b) :
    (∫⁻ z : DimerSpectralSample a D b K c,
      ENNReal.ofReal (dimerSpectralAngle z ^ (-(p : ℝ))) ∂dimerSpectralLaw a D b K c) ≤
      ENNReal.ofReal (integerInverseRadial (a * D) p / integerInverseRadial (a * (D * K)) p) *
        (ENNReal.ofReal ((D : ℝ) ^ (-(p : ℝ))) *
          ENNReal.ofReal (Real.Gamma ((b : ℝ) - p) * Real.Gamma (b * D : ℕ) /
            (Real.Gamma b * Real.Gamma ((b * D : ℕ) - (p : ℝ))))) := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (zero_lt_one.trans hD)
  let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let μW := law (Fin b × Fin D)
  let μB := law (Fin c × Fin K)
  let μU := law (Fin a × (Fin D × Fin K))
  let μV := law (Fin a × Fin D)
  let r := integerInverseRadial (a * D) p / integerInverseRadial (a * (D * K)) p
  let A (z : DimerSpectralSample a D b K c) := ENNReal.ofReal (dimerSpectralAngle z ^ (-(p : ℝ)))
  let J (z : Sample (Fin a × Fin D) × Sample (Fin b × Fin D)) :=
    ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ (-(p : ℝ)))
  have hA : Measurable A := (measurable_dimerSpectralAngle.pow_const _).ennreal_ofReal
  have hJ : Measurable J := (measurable_gaussianWishartAngular.pow_const _).ennreal_ofReal
  have hBound : ∀ᵐ y ∂μW.prod μB, (∫⁻ z, A (y, z) ∂μU) ≤
      ENNReal.ofReal r * ∫⁻ z, J (z, y.1) ∂μV := by
    have hW := gaussianProbeMatrix_trace_re_ae_pos (I := Fin D) (Nat.zero_lt_of_lt hb)
    have hB := gaussianProbeMatrix_trace_re_ae_pos (I := Fin K) hc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW, Measure.quasiMeasurePreserving_snd.ae hB]
      with y hyW hyB
    simpa only [A, dimerSpectralAngle, r, J, μV, μU] using
      recipientAngle_inverse_exchange_conditional (p := p) (a := a) (D := D) (b := b)
        ha (zero_lt_one.trans hD) hK hp y.1 hyW (normalizedGaussianWishart y.2)
        (normalizedGaussianWishart_posSemidef y.2) (normalizedGaussianWishart_trace y.2 hyB)
  rw [lintegral_prod A hA.aemeasurable]
  refine (lintegral_mono_ae hBound).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (measurePreserving_fst (μ := μW) (ν := μB)).lintegral_comp hJ.lintegral_prod_left',
    ← lintegral_prod_symm J hJ.aemeasurable]
  have hBeta := gaussianWishartAngular_inverse_nat_le (I := Fin D) ha (m := p) hb
    (by simpa only [Fintype.card_fin] using hD)
  simp only [Fintype.card_fin] at hBeta
  exact mul_le_mul' le_rfl hBeta

#print axioms measurable_dimerProbeMatrix_entry
#print axioms measurable_dimerNormalized_entry
#print axioms measurable_dimerSpectralAngle
#print axioms gaussianProbeMatrix_trace_re_ae_pos
#print axioms normalizedGaussianWishart_posSemidef
#print axioms normalizedGaussianWishart_trace
#print axioms measurable_probeTrace_joint
#print axioms dimerSpectralAngle_inverse_exchange_le

#print axioms recipientAngle_inverse_exchange_conditional

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
