import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorLaw

/-! Separate both independent Gaussian radii from the actual
rank-compressed two-donor angle. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Kronecker Matrix MatrixOrder

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

open PEPSProofs.ReadoutBorn.SevenDimerCertificate (radialMajorantQ radialMajorantQ_cast)

theorem twoDonorDimerNative_rpow_factor {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    (∫⁻ z : TwoDonorDimerNativeDraw a b, ENNReal.ofReal (twoDonorDimerNativeReadout z ^ s)
      ∂twoDonorDimerNativeLaw a b) =
      (∫⁻ z : Sample (Fin a × (Fin 7 × (Fin 2 × Fin 2))), ENNReal.ofReal (gaussianWishartRadial z ^ s)
        ∂law (Fin a × (Fin 7 × (Fin 2 × Fin 2)))) *
      (∫⁻ z : TwoDonorWhite b, ENNReal.ofReal (gaussianWishartRadial z ^ s) ∂law (Fin b × Fin 7)) *
      (∫⁻ z : TwoDonorDimerDraw a b, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ s) ∂twoDonorDimerLaw a b) := by
  let W := TwoDonorWhite b
  let B := TwoDonorCompressed × TwoDonorCompressed
  let U := Sample (Fin a × (Fin 7 × (Fin 2 × Fin 2)))
  let μW := law (Fin b × Fin 7)
  let μB := (law (Fin 7 × Fin 2)).prod (law (Fin 7 × Fin 2))
  let μU := law (Fin a × (Fin 7 × (Fin 2 × Fin 2)))
  let L (z : TwoDonorDimerDraw a b) := ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ s)
  let R (w : W) := ENNReal.ofReal (gaussianWishartRadial w ^ s)
  let A (z : W × B) := ∫⁻ u : U, L (z, u) ∂μU
  let C (w : W) := ∫⁻ y : B, A (w, y) ∂μB
  let rU := ∫⁻ u : U, ENNReal.ofReal (gaussianWishartRadial u ^ s) ∂μU
  have hL : Measurable L := (measurable_twoDonorDimerSpectralAngle.pow_const _).ennreal_ofReal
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
  have hAngle : (∫⁻ z, L z ∂twoDonorDimerLaw a b) = ∫⁻ w, C w ∂μW := by
    rw [lintegral_prod L hL.aemeasurable]
    change (∫⁻ y, A y ∂μW.prod μB) = _
    exact lintegral_prod A hA.aemeasurable
  have hWhite : (∫⁻ w, R w * C w ∂μW) = (∫⁻ w, R w ∂μW) * ∫⁻ w, C w ∂μW := by
    let _ : Nonempty (Fin b × Fin 7) := ⟨(⟨0, hb⟩, 0)⟩
    have hScale (r : ℝ) (hr : 0 < r) (w : W) : C (r • w) = C w := by
      unfold C A L twoDonorDimerSpectralAngle twoDonorDimerSpectralDensity
      simp only [normalizedGaussianWishart_real_smul hr.ne']
    simp_rw [hRF]
    exact gaussianLaw_radial_angular_lintegral F C hF hC hScale
  have hSlice (y : W × B) :
      (∫⁻ u : U, ENNReal.ofReal (twoDonorDimerCompressedReadout (a := a) (b := b) (y, u) ^ s) ∂μU) =
        rU * (R y.1 * A y) := by
    let Q := twoDonorDimerSpectralDensity y
    have hQ : Q.PosSemidef := twoDonorDimerSpectralDensity_posSemidef y
    have hRadius : 0 ≤ gaussianWishartRadial y.1 := by rw [gaussianWishartRadial_eq_norm_sq]; positivity
    have hEq (u : U) :
        ENNReal.ofReal (twoDonorDimerCompressedReadout (a := a) (b := b) (y, u) ^ s) =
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
  change (∫⁻ z : TwoDonorDimerNativeDraw a b, f (twoDonorDimerNativeReadout z) ∂_) = _
  rw [twoDonorDimerNative_reduce_lintegral hb f hf]
  let G (z : TwoDonorDimerDraw a b) := f (twoDonorDimerCompressedReadout z)
  have hG : Measurable G := hf.comp measurable_twoDonorDimerCompressedReadout
  change (∫⁻ z, G z ∂twoDonorDimerLaw a b) = rU * (∫⁻ w, R w ∂μW) * ∫⁻ z, L z ∂twoDonorDimerLaw a b
  rw [lintegral_prod G hG.aemeasurable]
  have hSlice' (y : W × B) : (∫⁻ u, G (y, u) ∂μU) = rU * (R y.1 * A y) := hSlice y
  refine (lintegral_congr hSlice').trans ?_
  have hRA : Measurable (fun y : W × B ↦ R y.1 * A y) := (hR.comp measurable_fst).mul hA
  have hSplit (w : W) : (∫⁻ y, R w * A (w, y) ∂μB) = R w * C w :=
    lintegral_const_mul _ (hA.comp (measurable_const.prodMk measurable_id))
  have hProd : (∫⁻ y, R y.1 * A y ∂μW.prod μB) = ∫⁻ w, R w * C w ∂μW :=
    (lintegral_prod _ hRA.aemeasurable).trans (lintegral_congr hSplit)
  rw [lintegral_const_mul _ hRA, hProd, hWhite, ← hAngle, ← mul_assoc]

#print axioms twoDonorDimerNative_rpow_factor

private theorem twoDonorRadial_eightThird_lintegral_eq {I : Type*} [Fintype I] {a n : ℕ}
    (hn : 3 < n) (hShape : a * Fintype.card I = n) :
    (∫⁻ z : Sample (Fin a × I), ENNReal.ofReal (gaussianWishartRadial z ^ (-(8 / 3 : ℝ)))
      ∂law (Fin a × I)) = ENNReal.ofReal (checkerboardSevenRadialMoment n (8 / 3)) := by
  have hm : 0 < a * Fintype.card I := by omega
  have hms : 0 < ((a * Fintype.card I : ℕ) : ℝ) + -(8 / 3 : ℝ) := by
    rw [hShape]
    have hn' : (3 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [gaussianWishartRadial_rpow_lintegral hm hms]
  simp only [hShape, neg_neg, ← sub_eq_add_neg, checkerboardSevenRadialMoment, mul_div_assoc]

/-- Two analytic radial majorants and a rational cube comparison turn
an upper bound for the angle into a bound for the original readout. -/
theorem twoDonorDimerNative_inverse_le_of_angle {a b : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    {u p : ℚ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hAngle : (∫⁻ z : TwoDonorDimerDraw a b,
      ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ (-(8 / 3 : ℝ))) ∂twoDonorDimerLaw a b) ≤ ENNReal.ofReal (u : ℝ))
    (hNumeric : radialMajorantQ (a * 28) * radialMajorantQ (7 * b) * u ^ 3 ≤ p ^ 3) :
    (∫⁻ z : TwoDonorDimerNativeDraw a b,
      ENNReal.ofReal (twoDonorDimerNativeReadout z ^ (-(8 / 3 : ℝ))) ∂twoDonorDimerNativeLaw a b) ≤
      ENNReal.ofReal (p : ℝ) := by
  let R := checkerboardSevenRadialMoment (a * 28 : ℕ) (8 / 3)
  let S := checkerboardSevenRadialMoment (7 * b : ℕ) (8 / 3)
  let U : ℝ := u
  let P : ℝ := p
  have hA : 14 ≤ a * 28 := by omega
  have hB : 14 ≤ 7 * b := by omega
  have hA' : (14 : ℝ) ≤ (a * 28 : ℕ) := by exact_mod_cast hA
  have hB' : (14 : ℝ) ≤ (7 * b : ℕ) := by exact_mod_cast hB
  have h₀ (n : ℝ) (hn : 14 ≤ n) : 0 ≤ checkerboardSevenRadialMoment n (8 / 3) := by
    unfold checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos (show 0 < n - 8 / 3 by linarith),
      Real.Gamma_pos_of_pos (show 0 < n by linarith)]
  have hR : 0 ≤ R := h₀ _ hA'
  have hS : 0 ≤ S := h₀ _ hB'
  have hU : 0 ≤ U := Rat.cast_nonneg.mpr hu
  have hP : 0 ≤ P := Rat.cast_nonneg.mpr hp
  have hRc : R ^ 3 ≤ checkerboardSevenRadialMajorant (a * 28 : ℕ) :=
    checkerboardSeven_radial_cube_le_majorant hA'
  have hSc : S ^ 3 ≤ checkerboardSevenRadialMajorant (7 * b : ℕ) :=
    checkerboardSeven_radial_cube_le_majorant hB'
  have hCube : checkerboardSevenRadialMajorant (a * 28 : ℕ) * checkerboardSevenRadialMajorant (7 * b : ℕ) * U ^ 3 ≤ P ^ 3 := by
    simpa only [Rat.cast_mul, Rat.cast_pow, radialMajorantQ_cast, U, P] using
      (Rat.cast_le (K := ℝ).mpr hNumeric)
  have hBound : R * S * U ≤ P := by
    have hPower : (R * S * U) ^ 3 ≤ P ^ 3 := by
      rw [mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hRc hSc (pow_nonneg hS _) ((pow_nonneg hR 3).trans hRc))
        (pow_nonneg hU 3)).trans hCube
    by_contra! hh
    exact (not_lt_of_ge hPower) (pow_lt_pow_left₀ hh hP (by decide : 3 ≠ 0))
  rw [twoDonorDimerNative_rpow_factor ha (by omega),
    twoDonorRadial_eightThird_lintegral_eq (I := Fin 7 × (Fin 2 × Fin 2)) (a := a) (by omega : 3 < a * 28)
      (by simp [Fintype.card_prod]),
    twoDonorRadial_eightThird_lintegral_eq (I := Fin 7) (a := b) (by omega : 3 < 7 * b) (by simp [Nat.mul_comm])]
  refine (mul_le_mul' le_rfl hAngle).trans ?_
  change ENNReal.ofReal R * ENNReal.ofReal S * ENNReal.ofReal U ≤ ENNReal.ofReal P
  rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR hS)]
  exact ENNReal.ofReal_le_ofReal hBound

#print axioms twoDonorDimerNative_inverse_le_of_angle

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
