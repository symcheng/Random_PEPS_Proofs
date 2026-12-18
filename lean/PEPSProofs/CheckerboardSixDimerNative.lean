import PEPSProofs.CheckerboardSixDimerRadial
import PEPSProofs.CheckerboardSevenGiftDimerTrace
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorNative
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorReindex

/-! Six-row dimer inverse moments on the original independent Gaussian
draws, with a white covariance and one or two uncompressed donations. -/

open Matrix MeasureTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

private def negMoment (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(8 / 3 : ℝ)))

private theorem measurable_negMoment : Measurable negMoment := by
  exact (measurable_id'.pow_const _).ennreal_ofReal

private def negRadial (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (checkerboardSevenRadialMoment n (8 / 3))

private theorem negRadial_eq {I : Type} [Fintype I] {a n : ℕ} (hn : 3 < n)
    (he : a * Fintype.card I = n) :
    (∫⁻ u, negMoment (gaussianWishartRadial u) ∂law (Fin a × I)) = negRadial n := by
  have hs : 0 < ((a * Fintype.card I : ℕ) : ℝ) + -(8 / 3 : ℝ) := by
    rw [he]
    linarith [show (3 : ℝ) < n by exact_mod_cast hn]
  simpa only [negMoment, he, negRadial, neg_neg, ← sub_eq_add_neg, checkerboardSevenRadialMoment,
    mul_div_assoc] using gaussianWishartRadial_rpow_lintegral (by omega) hs

variable {b : ℕ} {K : Type} [Fintype K] [DecidableEq K]

private def angleGiven (B : Matrix K K ℂ) (w : Sample (Fin b × Fin 6)) : ℝ≥0∞ :=
  ∫⁻ x, negMoment (recipientAngle (normalizedGaussianWishart w ⊗ₖ B) x)
    ∂law (Fin 6 × (Fin 6 × K))

private theorem measurable_angleGiven (B : Matrix K K ℂ) :
    Measurable (angleGiven (b := b) B) := by
  let A (w : Sample (Fin b × Fin 6)) := normalizedGaussianWishart w ⊗ₖ B
  have hA (i j : Fin 6 × K) : Measurable (fun w ↦ A w i j) :=
    (measurable_dimerNormalized_entry i.1 j.1).mul_const _
  have h := measurable_probeTrace_joint (a := 6) (A := A) hA
  exact (measurable_negMoment.comp
    ((h.div ((measurable_gaussianProbeTrace 1).comp measurable_snd)).const_mul _)).lintegral_prod_right'

private theorem white_radius_factor (hb : 0 < b) (B : Matrix K K ℂ) :
    (∫⁻ w, negMoment (gaussianWishartRadial w) * angleGiven B w ∂law (Fin b × Fin 6)) =
      negRadial (6 * b) * ∫⁻ w, angleGiven B w ∂law (Fin b × Fin 6) := by
  let _ : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  let F (r : ℝ) := negMoment (r ^ 2 / (2 * (b : ℝ) * 6))
  have hF : Measurable F := measurable_negMoment.comp ((measurable_id'.pow_const (2 : ℕ)).div_const _)
  have he (w : Sample (Fin b × Fin 6)) : negMoment (gaussianWishartRadial w) = F ‖w‖ := by
    rw [gaussianWishartRadial_eq_norm_sq]
    simp [F, mul_assoc]
  have hScale (r : ℝ) (hr : 0 < r) (w : Sample (Fin b × Fin 6)) :
      angleGiven B (r • w) = angleGiven B w := by
    simp only [angleGiven, normalizedGaussianWishart_real_smul hr.ne']
  rw [← negRadial_eq (a := b) (I := Fin 6) (by omega : 3 < 6 * b) (by simp [Nat.mul_comm])]
  simp_rw [he]
  exact gaussianLaw_radial_angular_lintegral F _ hF (measurable_angleGiven B) hScale

private def scaledProbe (B : Matrix K K ℂ) (w : Sample (Fin b × Fin 6)) : ℝ≥0∞ :=
  ∫⁻ x, negMoment (gaussianWishartRadial w * gaussianProbeTrace (normalizedGaussianWishart w ⊗ₖ B) x)
    ∂law (Fin 6 × (Fin 6 × K))

private theorem recipient_radius_factor [Nonempty K] (B : Matrix K K ℂ) (hB : B.PosSemidef)
    (w : Sample (Fin b × Fin 6)) :
    scaledProbe B w =
      negRadial (36 * Fintype.card K) * (negMoment (gaussianWishartRadial w) * angleGiven B w) := by
  let Q := normalizedGaussianWishart w ⊗ₖ B
  have hQ : Q.PosSemidef := (normalizedGaussianWishart_posSemidef w).kronecker hB
  have hr : 0 ≤ gaussianWishartRadial w := by rw [gaussianWishartRadial_eq_norm_sq]; positivity
  have he (x : Sample (Fin 6 × (Fin 6 × K))) :
      negMoment (gaussianWishartRadial w * gaussianProbeTrace Q x) =
        negMoment (gaussianWishartRadial w) * negMoment (gaussianProbeTrace Q x) := by
    have hp : 0 ≤ gaussianProbeTrace Q x :=
      (Complex.nonneg_iff.mp (hQ.trace_mul_nonneg (gaussianProbeMatrix_posSemidef x))).1
    unfold negMoment
    rw [Real.mul_rpow hr hp, ENNReal.ofReal_mul (Real.rpow_nonneg hr _)]
  have hc : 3 < 36 * Fintype.card K := by have := Fintype.card_pos (α := K); omega
  have hR := negRadial_eq (a := 6) (I := Fin 6 × K) hc (by simp; ring)
  change (∫⁻ x, negMoment (gaussianWishartRadial w * gaussianProbeTrace Q x)
    ∂law (Fin 6 × (Fin 6 × K))) = _
  simp_rw [he]
  have hfin : negMoment (gaussianWishartRadial w) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hfin,
    mul_left_comm (negRadial (36 * Fintype.card K)), ← hR]
  exact congrArg (fun z ↦ negMoment (gaussianWishartRadial w) * z)
    (recipientProbe_radial_angle_lintegral (by decide : 0 < 6) Q hQ (-(8 / 3 : ℝ)))

private theorem scaledProbe_factor [Nonempty K] (hb : 0 < b)
    (B : Matrix K K ℂ) (hB : B.PosSemidef) :
    (∫⁻ w, scaledProbe B w ∂law (Fin b × Fin 6)) =
      negRadial (36 * Fintype.card K) * negRadial (6 * b) *
        ∫⁻ w, angleGiven B w ∂law (Fin b × Fin 6) := by
  have hfin : negRadial (36 * Fintype.card K) ≠ ⊤ := ENNReal.ofReal_ne_top
  simp_rw [recipient_radius_factor B hB]
  rw [lintegral_const_mul' _ _ hfin, white_radius_factor hb, mul_assoc]

/-- Inverse moment of a white matrix and a recipient, at a fixed
matrix on the donated legs. The internal bond has size six. -/
def sixDimerProbeMoment (b : ℕ) (B : Matrix K K ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ x, ENNReal.ofReal
    ((gaussianProbeTrace (gaussianProbeMatrix w ⊗ₖ B) x / 6) ^ (-(8 / 3 : ℝ)))
    ∂law (Fin 6 × (Fin 6 × K)) ∂law (Fin b × Fin 6)

omit [DecidableEq K] in
private theorem sixDimerProbeMoment_eq (hb : 0 < b) (B : Matrix K K ℂ) :
    sixDimerProbeMoment b B = ∫⁻ w, scaledProbe B w ∂law (Fin b × Fin 6) := by
  apply lintegral_congr_ae
  filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 6) hb] with w hw
  apply lintegral_congr
  intro x
  apply congrArg negMoment
  unfold gaussianWishartRadial normalizedGaussianWishart
  rw [Matrix.smul_kronecker]
  unfold gaussianProbeTrace
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Fintype.card_fin]
  field_simp [hw.ne']
  norm_num [mul_comm]

private theorem one_probe (hb : 0 < b) (y : Sample (Fin 2 × Fin 6)) :
    sixDimerProbeMoment b (donorDensity y) =
      negRadial (36 * 2) * negRadial (6 * b) *
        ∫⁻ w, angleGiven (normalizedGaussianWishart (oppositeDonorSample 6 y)) w
          ∂law (Fin b × Fin 6) := by
  let z := oppositeDonorSample 6 y
  have h := scaledProbe_factor hb _ (normalizedGaussianWishart_posSemidef z)
  rw [Fintype.card_fin] at h
  rw [sixDimerProbeMoment_eq hb]
  refine Eq.trans (lintegral_congr_ae ?_) h
  filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 6) hb] with w hw
  exact native_dimer_singleGift_conditional_lintegral (by decide : 2 ≤ 6) 6 _
    (normalizedGaussianWishart_posSemidef w) (normalizedGaussianWishart_trace w hw) y
    (fun t ↦ negMoment (gaussianWishartRadial w * t))
    (measurable_negMoment.comp (measurable_id'.const_mul _))

private theorem two_probe (hb : 0 < b) (y : Sample (Fin 2 × Fin 6) × Sample (Fin 2 × Fin 6)) :
    let z := (oppositeDonorSample 6 y.1, oppositeDonorSample 6 y.2)
    sixDimerProbeMoment b (donorDensity y.1 ⊗ₖ donorDensity y.2) =
      negRadial (36 * 4) * negRadial (6 * b) *
        ∫⁻ w, angleGiven (sixDimerGiftPair z) w ∂law (Fin b × Fin 6) := by
  intro z
  let B := normalizedGaussianWishart z.1 ⊗ₖ normalizedGaussianWishart z.2
  have hB : B.PosSemidef := (normalizedGaussianWishart_posSemidef z.1).kronecker
    (normalizedGaussianWishart_posSemidef z.2)
  have h := scaledProbe_factor hb B hB
  rw [show Fintype.card (Fin 2 × Fin 2) = 4 by decide] at h
  rw [sixDimerProbeMoment_eq hb]
  refine Eq.trans (lintegral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [gaussianProbeMatrix_trace_re_ae_pos (I := Fin 6) hb] with w hw
    exact nativeDimer_twoDonor_conditional_lintegral (by decide : 2 ≤ 6) 6 _
      (normalizedGaussianWishart_posSemidef w) (normalizedGaussianWishart_trace w hw) y.1 y.2
      (fun t ↦ negMoment (gaussianWishartRadial w * t))
      (measurable_negMoment.comp (measurable_id'.const_mul _))
  · apply congrArg (negRadial (36 * 4) * negRadial (6 * b) * ·)
    refine lintegral_congr fun w ↦ ?_
    let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    exact recipientAngle_reindex_lintegral (a := 6) ((Equiv.refl (Fin 6)).prodCongr e)
      (normalizedGaussianWishart w ⊗ₖ B) negMoment measurable_negMoment

private theorem one_angle_integral (b : ℕ) :
    (∫⁻ t, negMoment t ∂sixDimerShiftLaw b 1 1) =
      ∫⁻ z, ∫⁻ w, angleGiven (normalizedGaussianWishart z) w ∂law (Fin b × Fin 6)
        ∂law (Fin 6 × Fin 2) := by
  let f (z : DimerSpectralSample 6 6 b 2 6) := negMoment (dimerSpectralAngle z)
  have hf : Measurable f := measurable_negMoment.comp measurable_dimerSpectralAngle
  rw [sixDimer_one_law, lintegral_map measurable_negMoment measurable_dimerSpectralAngle]
  exact (lintegral_prod f hf.aemeasurable).trans
    (lintegral_prod_symm _ hf.lintegral_prod_right'.aemeasurable)

/-- One independent, original two-by-six donation. -/
theorem sixDimer_one_inverse (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (∫⁻ y, sixDimerProbeMoment b (donorDensity y) ∂law (Fin 2 × Fin 6)) ≤
      ENNReal.ofReal (sixDimerInverseQ p j 1 : ℝ) := by
  intro b
  have hb : 0 < b := by unfold b; positivity
  let F (z : SixDimerGift) := ∫⁻ w, angleGiven (normalizedGaussianWishart z) w ∂law (Fin b × Fin 6)
  let e := (oppositeDonorSample 6).toHomeomorph.toMeasurableEquiv
  have h := (oppositeDonorSample_measurePreserving 6).lintegral_comp_emb e.measurableEmbedding F
  have hfin : negRadial (36 * 2) * negRadial (6 * b) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (lintegral_congr (one_probe hb)).le.trans ?_
  rw [lintegral_const_mul' _ _ hfin]
  change negRadial (36 * 2) * negRadial (6 * b) *
    (∫⁻ y, F (oppositeDonorSample 6 y) ∂law (Fin 2 × Fin 6)) ≤ _
  rw [h, show (∫⁻ z, F z ∂law (Fin 6 × Fin 2)) =
    ∫⁻ t, negMoment t ∂sixDimerShiftLaw b 1 1 from (one_angle_integral b).symm]
  exact sixDimer_radial_angle p j 1

/-- Two independent donations with both original six-dimensional legs.
The only parameters are the physical base and the white width index. -/
theorem sixDimer_two_inverse (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    (∫⁻ y, sixDimerProbeMoment b (donorDensity y.1 ⊗ₖ donorDensity y.2)
      ∂(law (Fin 2 × Fin 6)).prod (law (Fin 2 × Fin 6))) ≤
      ENNReal.ofReal (sixDimerInverseQ p j 2 : ℝ) := by
  intro b
  have hb : 0 < b := by unfold b; positivity
  let F (z : SixDimerGift × SixDimerGift) :=
    ∫⁻ w, angleGiven (sixDimerGiftPair z) w ∂law (Fin b × Fin 6)
  let e := (oppositeDonorSample 6).toHomeomorph.toMeasurableEquiv
  have hm := oppositeDonorSample_measurePreserving 6
  have h := (hm.prod hm).lintegral_comp_emb (e.prodCongr e).measurableEmbedding F
  have hfin : negRadial (36 * 4) * negRadial (6 * b) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (lintegral_congr (two_probe hb)).le.trans ?_
  rw [lintegral_const_mul' _ _ hfin]
  refine (mul_le_mul' le_rfl h.le).trans ?_
  rw [show (∫⁻ z, F z ∂(law (Fin 6 × Fin 2)).prod (law (Fin 6 × Fin 2))) =
      ∫⁻ t, negMoment t ∂sixDimerShiftLaw b 1 2 from
    (sixDimer_two_integral b negMoment measurable_negMoment).symm]
  exact sixDimer_radial_angle p j 2

end PEPSProofs.ReadoutBorn
