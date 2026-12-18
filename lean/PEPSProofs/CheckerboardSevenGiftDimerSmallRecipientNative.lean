import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientAngular

/-! Exact rank reduction and radial factorization for a native
single-donation dimer. The recipient row count is an explicit
parameter, so the same law covers the seven-row endpoint. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

abbrev SingleGiftDimerNativeDrawWithRows (a b : ℕ) :=
  (Sample (Fin b × Fin 7) × Sample (Fin 2 × Fin 7)) × Sample (Fin a × (Fin 7 × Fin 7))

abbrev singleGiftDimerNativeLawWithRows (a b : ℕ) : Measure (SingleGiftDimerNativeDrawWithRows a b) :=
  ((law (Fin b × Fin 7)).prod (law (Fin 2 × Fin 7))).prod (law (Fin a × (Fin 7 × Fin 7)))

/-- The mean-one white radius multiplies the black probe against the
retained white covariance and the native donated density. -/
def singleGiftDimerNativeReadoutWithRows {a b : ℕ} (z : SingleGiftDimerNativeDrawWithRows a b) : ℝ :=
  gaussianWishartRadial z.1.1 *
    gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ donorDensity z.1.2) z.2

private def singleGiftDimerReducedReadout {a b : ℕ} (z : DimerSpectralSample a 7 b 2 7) : ℝ :=
  gaussianWishartRadial z.1.1 *
    gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ normalizedGaussianWishart z.1.2) z.2

private theorem donorDensity_eq_normalizedGaussianWishart {D : ℕ} (y : Sample (Fin 2 × Fin D)) :
    donorDensity y = normalizedGaussianWishart y := by
  let M := donorMatrix y * (donorMatrix y)ᴴ
  have h : gaussianProbeMatrix y = ((2 : ℝ)⁻¹) • M := rfl
  unfold donorDensity traceNormalized normalizedGaussianWishart
  rw [h, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_smul, _root_.mul_inv_rev,
    inv_inv, mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]

private theorem measurable_singleGiftDimerReadout {a b K c : ℕ} :
    Measurable (fun z : DimerSpectralSample a 7 b K c ↦
      gaussianWishartRadial z.1.1 *
        gaussianProbeTrace (normalizedGaussianWishart z.1.1 ⊗ₖ normalizedGaussianWishart z.1.2) z.2) := by
  have hR : Measurable (gaussianWishartRadial : Sample (Fin b × Fin 7) → ℝ) := by
    change Measurable (fun w : Sample (Fin b × Fin 7) ↦ gaussianWishartRadial w)
    simp only [gaussianWishartRadial_eq_norm_sq]
    exact (continuous_norm.measurable.pow_const (2 : ℕ)).div_const _
  refine (hR.comp (measurable_fst.comp measurable_fst)).mul
    (measurable_probeTrace_joint (a := a) (A := fun y : Sample (Fin b × Fin 7) × Sample (Fin c × Fin K) ↦
      normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2) ?_)
  intro i j
  exact ((measurable_dimerNormalized_entry i.1 j.1).comp measurable_fst).mul
    ((measurable_dimerNormalized_entry i.2 j.2).comp measurable_snd)

theorem singleGiftDimerNative_reduce_lintegral {a b : ℕ} (hb : 0 < b)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : SingleGiftDimerNativeDrawWithRows a b, f (singleGiftDimerNativeReadoutWithRows z) ∂singleGiftDimerNativeLawWithRows a b) =
      ∫⁻ z : DimerSpectralSample a 7 b 2 7, f (singleGiftDimerReducedReadout z) ∂dimerSpectralLaw a 7 b 2 7 := by
  let E (y : Sample (Fin b × Fin 7) × Sample (Fin 2 × Fin 7)) := (y.1, oppositeDonorSample 7 y.2)
  have hE : MeasurePreserving E ((law (Fin b × Fin 7)).prod (law (Fin 2 × Fin 7)))
      ((law (Fin b × Fin 7)).prod (law (Fin 7 × Fin 2))) :=
    (MeasurePreserving.id _).prod (oppositeDonorSample_measurePreserving 7)
  have hNm : Measurable (singleGiftDimerNativeReadoutWithRows (a := a) (b := b)) := by
    change Measurable (fun z : SingleGiftDimerNativeDrawWithRows a b ↦ singleGiftDimerNativeReadoutWithRows z)
    simp only [singleGiftDimerNativeReadoutWithRows, donorDensity_eq_normalizedGaussianWishart]
    exact measurable_singleGiftDimerReadout
  let N (z : SingleGiftDimerNativeDrawWithRows a b) := f (singleGiftDimerNativeReadoutWithRows z)
  let C (z : DimerSpectralSample a 7 b 2 7) := f (singleGiftDimerReducedReadout z)
  have hN : Measurable N := hf.comp hNm
  have hC : Measurable C := hf.comp measurable_singleGiftDimerReadout
  change (∫⁻ z, N z ∂singleGiftDimerNativeLawWithRows a b) = ∫⁻ z, C z ∂dimerSpectralLaw a 7 b 2 7
  rw [lintegral_prod N hN.aemeasurable, lintegral_prod C hC.aemeasurable]
  refine (lintegral_congr_ae ?_).trans (hE.lintegral_comp hC.lintegral_prod_right')
  have hWhite := gaussianProbeMatrix_trace_re_ae_pos (I := Fin 7) hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hWhite] with y hy
  let g (t : ℝ) := f (gaussianWishartRadial y.1 * t)
  exact native_dimer_singleGift_conditional_lintegral (by decide : 2 ≤ 7) a _
    (normalizedGaussianWishart_posSemidef y.1) (normalizedGaussianWishart_trace y.1 hy) y.2 g
    (hf.comp (measurable_id'.const_mul _))

/-- The two Gaussian radial moments separate exactly from the native
readout at any real power, after accounting for the rank-two donor. -/
theorem singleGiftDimerNative_rpow_factor {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    (∫⁻ z : SingleGiftDimerNativeDrawWithRows a b, ENNReal.ofReal (singleGiftDimerNativeReadoutWithRows z ^ s)
      ∂singleGiftDimerNativeLawWithRows a b) =
      (∫⁻ z : Sample (Fin a × (Fin 7 × Fin 2)), ENNReal.ofReal (gaussianWishartRadial z ^ s)
        ∂law (Fin a × (Fin 7 × Fin 2))) *
      (∫⁻ z : Sample (Fin b × Fin 7), ENNReal.ofReal (gaussianWishartRadial z ^ s) ∂law (Fin b × Fin 7)) *
      (∫⁻ z : DimerSpectralSample a 7 b 2 7, ENNReal.ofReal (dimerSpectralAngle z ^ s)
        ∂dimerSpectralLaw a 7 b 2 7) := by
  let W := Sample (Fin b × Fin 7)
  let B := Sample (Fin 7 × Fin 2)
  let U := Sample (Fin a × (Fin 7 × Fin 2))
  let μW := law (Fin b × Fin 7)
  let μB := law (Fin 7 × Fin 2)
  let μU := law (Fin a × (Fin 7 × Fin 2))
  let L (z : DimerSpectralSample a 7 b 2 7) := ENNReal.ofReal (dimerSpectralAngle z ^ s)
  let R (w : W) := ENNReal.ofReal (gaussianWishartRadial w ^ s)
  let A (z : W × B) := ∫⁻ u : U, L (z, u) ∂μU
  let C (w : W) := ∫⁻ y : B, A (w, y) ∂μB
  let rU := ∫⁻ u : U, ENNReal.ofReal (gaussianWishartRadial u ^ s) ∂μU
  have hL : Measurable L := (measurable_dimerSpectralAngle.pow_const _).ennreal_ofReal
  have hA : Measurable A := hL.lintegral_prod_right'
  have hC : Measurable C := hA.lintegral_prod_right'
  let F (r : ℝ) := ENNReal.ofReal ((r ^ 2 / (2 * (b : ℝ) * 7)) ^ s)
  have hF : Measurable F := ((measurable_id'.pow_const (2 : ℕ)).div_const _ |>.pow_const s).ennreal_ofReal
  have hRF (w : W) : R w = F ‖w‖ := by
    unfold R F
    rw [gaussianWishartRadial_eq_norm_sq]
    simp [Fintype.card_fin, mul_assoc]
  have hR : Measurable R := by
    rw [show R = F ∘ norm from funext hRF]
    exact hF.comp continuous_norm.measurable
  have hAngle : (∫⁻ z, L z ∂dimerSpectralLaw a 7 b 2 7) = ∫⁻ w, C w ∂μW := by
    rw [lintegral_prod L hL.aemeasurable]
    change (∫⁻ y, A y ∂μW.prod μB) = _
    exact lintegral_prod A hA.aemeasurable
  have hWhite : (∫⁻ w, R w * C w ∂μW) = (∫⁻ w, R w ∂μW) * ∫⁻ w, C w ∂μW := by
    let _ : Nonempty (Fin b × Fin 7) := ⟨(⟨0, hb⟩, 0)⟩
    have hScale (r : ℝ) (hr : 0 < r) (w : W) : C (r • w) = C w := by
      unfold C A L dimerSpectralAngle
      simp only [normalizedGaussianWishart_real_smul hr.ne']
    simp_rw [hRF]
    exact gaussianLaw_radial_angular_lintegral F C hF hC hScale
  have hSlice (y : W × B) :
      (∫⁻ u : U, ENNReal.ofReal (singleGiftDimerReducedReadout (a := a) (b := b) (y, u) ^ s) ∂μU) =
        rU * (R y.1 * A y) := by
    let Q := normalizedGaussianWishart y.1 ⊗ₖ normalizedGaussianWishart y.2
    have hQ : Q.PosSemidef :=
      (normalizedGaussianWishart_posSemidef y.1).kronecker (normalizedGaussianWishart_posSemidef y.2)
    have hRadius : 0 ≤ gaussianWishartRadial y.1 := by rw [gaussianWishartRadial_eq_norm_sq]; positivity
    have hEq (u : U) :
        ENNReal.ofReal (singleGiftDimerReducedReadout (a := a) (b := b) (y, u) ^ s) =
          R y.1 * ENNReal.ofReal (gaussianProbeTrace Q u ^ s) := by
      have hProbe : 0 ≤ gaussianProbeTrace Q u :=
        (Complex.nonneg_iff.mp (hQ.trace_mul_nonneg (gaussianProbeMatrix_posSemidef u))).1
      change ENNReal.ofReal ((gaussianWishartRadial y.1 * gaussianProbeTrace Q u) ^ s) = _
      rw [Real.mul_rpow hRadius hProbe, ENNReal.ofReal_mul (Real.rpow_nonneg hRadius _)]
    simp_rw [hEq]
    rw [lintegral_const_mul _ ((measurable_gaussianProbeTrace _).pow_const _).ennreal_ofReal,
      recipientProbe_radial_angle_lintegral ha Q hQ s]
    change R y.1 * (rU * A y) = _
    ac_rfl
  let f (t : ℝ) := ENNReal.ofReal (t ^ s)
  have hf : Measurable f := (measurable_id'.pow_const _).ennreal_ofReal
  change (∫⁻ z : SingleGiftDimerNativeDrawWithRows a b, f (singleGiftDimerNativeReadoutWithRows z) ∂_) = _
  rw [singleGiftDimerNative_reduce_lintegral hb f hf]
  let G (z : DimerSpectralSample a 7 b 2 7) := f (singleGiftDimerReducedReadout z)
  have hG : Measurable G := hf.comp measurable_singleGiftDimerReadout
  change (∫⁻ z, G z ∂dimerSpectralLaw a 7 b 2 7) = rU * (∫⁻ w, R w ∂μW) * ∫⁻ z, L z ∂dimerSpectralLaw a 7 b 2 7
  rw [lintegral_prod G hG.aemeasurable]
  have hSlice' (y : W × B) : (∫⁻ u, G (y, u) ∂μU) = rU * (R y.1 * A y) := hSlice y
  refine (lintegral_congr hSlice').trans ?_
  have hRA : Measurable (fun y : W × B ↦ R y.1 * A y) := (hR.comp measurable_fst).mul hA
  have hSplit (w : W) : (∫⁻ y, R w * A (w, y) ∂μB) = R w * C w :=
    lintegral_const_mul _ (hA.comp (measurable_const.prodMk measurable_id))
  have hProd : (∫⁻ y, R y.1 * A y ∂μW.prod μB) = ∫⁻ w, R w * C w ∂μW :=
    (lintegral_prod _ hRA.aemeasurable).trans (lintegral_congr hSplit)
  rw [lintegral_const_mul _ hRA, hProd, hWhite, ← hAngle, ← mul_assoc]

#print axioms singleGiftDimerNative_reduce_lintegral
#print axioms singleGiftDimerNative_rpow_factor

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
