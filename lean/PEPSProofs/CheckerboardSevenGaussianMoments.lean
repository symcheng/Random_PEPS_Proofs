import PEPSProofs.ReadoutDeletionEightDimerMoment
import PEPSProofs.CheckerboardSevenCertificate
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Gaussian radial and angular inverse moments in the dimension-seven
routing certificate, including the six singleton endpoints without gifts. -/

open MeasureTheory QICLean.ComplexGaussian Filter
open scoped ENNReal BigOperators ComplexOrder Matrix MatrixOrder Topology

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The inverse moment of a mean-one Gamma variable of shape `n`. -/
def checkerboardSevenRadialMoment (n s : ℝ) : ℝ :=
  n ^ s * Real.Gamma (n - s) / Real.Gamma n

/-- The radius of the actual normalized Gaussian block has the inverse
moment used by the dimension-seven verifier. -/
theorem checkerboardSeven_gaussianColumnMean_inverse_exact {n : ℕ} {s : ℝ}
    (hs : 0 < s) (hn : s < n) :
    (∫⁻ x : Sample (Fin n), ENNReal.ofReal (gaussianColumnMean x ^ (-s)) ∂law (Fin n)) =
      ENNReal.ofReal (checkerboardSevenRadialMoment n s) := by
  have hn' : 0 < (n : ℝ) := hs.trans hn
  have hfun (x : Sample (Fin n)) :
      ENNReal.ofReal (gaussianColumnMean x ^ (-s)) =
        ENNReal.ofReal ((n : ℝ) ^ s) *
          ENNReal.ofReal (gaussianColumnEnergy x ^ (-s)) := by
    have hx : 0 ≤ gaussianColumnEnergy x := by unfold gaussianColumnEnergy; positivity
    rw [gaussianColumnMean, Real.div_rpow hx hn'.le, Real.rpow_neg hn'.le, div_inv_eq_mul,
      mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hn'.le _)]
  simp_rw [hfun]
  have hMeas : Measurable (fun x : Sample (Fin n) ↦ ENNReal.ofReal (gaussianColumnEnergy x ^ (-s))) := by
    simp only [gaussianColumnEnergy, norm_coordinate_sq]
    fun_prop
  rw [lintegral_const_mul _ hMeas, gaussianColumnEnergy_inverse_rpow_exact hs hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hn'.le _), checkerboardSevenRadialMoment, mul_div_assoc]

/-- The finite shape product that moves the Gamma ratio from `n+t` back
to `n`, without asymptotics. -/
def checkerboardSevenShapeTransport (n s : ℝ) (t : ℕ) : ℝ :=
  ∏ j ∈ Finset.range t, (n + j) / (n + j - s)

/-- Iterating the Gamma recurrence gives precisely the product in the
certificate. -/
theorem checkerboardSeven_gammaRatio_transport {n s : ℝ}
    (hs : 0 < s) (hn : s < n) (t : ℕ) :
    Real.Gamma (n - s) / Real.Gamma n =
      checkerboardSevenShapeTransport n s t * (Real.Gamma (n + t - s) / Real.Gamma (n + t)) := by
  induction t with
  | zero => simp [checkerboardSevenShapeTransport]
  | succ t ih =>
      have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
      have hnt : 0 < n + (t : ℝ) := by linarith
      have hsub : 0 < n + (t : ℝ) - s := by linarith
      rw [ih]
      simp only [checkerboardSevenShapeTransport, Finset.prod_range_succ, Nat.cast_succ]
      rw [
        show n + ((t : ℝ) + 1) - s = n + t - s + 1 by ring,
        show n + ((t : ℝ) + 1) = n + t + 1 by ring,
        Real.Gamma_add_one hsub.ne', Real.Gamma_add_one hnt.ne']
      field_simp [hsub.ne', hnt.ne', (Real.Gamma_pos_of_pos hnt).ne']

/-- Exact transport of the normalized inverse moment. The scale term is
needed because the two Gamma variables both have mean one. -/
theorem checkerboardSeven_radial_transport {n s : ℝ}
    (hs : 0 < s) (hn : s < n) (t : ℕ) :
    checkerboardSevenRadialMoment n s =
      (n / (n + t)) ^ s * checkerboardSevenShapeTransport n s t *
        checkerboardSevenRadialMoment (n + t) s := by
  have hn' : 0 < n := hs.trans hn
  have hnt : 0 < n + (t : ℝ) := by positivity
  unfold checkerboardSevenRadialMoment
  rw [mul_div_assoc, checkerboardSeven_gammaRatio_transport hs hn t,
    Real.div_rpow hn'.le hnt.le]
  field_simp [(Real.rpow_pos_of_pos hnt s).ne', (Real.Gamma_pos_of_pos hnt).ne']

private theorem radial_rpow_eightThird_cube {n : ℝ} (hn : 0 < n) :
    (n ^ (8 / 3 : ℝ)) ^ (3 : ℕ) = n ^ (8 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  norm_num [Real.rpow_natCast]

/-- Log-convexity at shape `n` bounds the cubed inverse moment at order
eight thirds by the two integer inverse moments. -/
theorem checkerboardSeven_radial_eightThird_cube_le {n : ℝ} (hn : 3 < n) :
    checkerboardSevenRadialMoment n (8 / 3) ^ 3 ≤
      checkerboardSevenRadialMoment n 2 * checkerboardSevenRadialMoment n 3 ^ 2 := by
  let a := Real.Gamma (n - 2)
  let b := Real.Gamma (n - 3)
  let c := Real.Gamma (n - 8 / 3)
  have ha : 0 < a := Real.Gamma_pos_of_pos (by linarith)
  have hb : 0 < b := Real.Gamma_pos_of_pos (by linarith)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hn' : 0 < n := by linarith
  have hG : c ≤ a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
    have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      (s := n - 2) (t := n - 3) (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ))
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 3 : ℝ) * (n - 2) + (2 / 3 : ℝ) * (n - 3) = n - 8 / 3 by ring] at h
    exact h
  have hCube : c ^ 3 ≤ a * b ^ 2 := by
    have h := pow_le_pow_left₀ hc.le hG 3
    rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 3 : ℝ)), ← Real.rpow_natCast (b ^ (2 / 3 : ℝ)),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le] at h
    norm_num [Real.rpow_two] at h
    exact h
  calc
    _ = n ^ 8 * c ^ 3 / (Real.Gamma n) ^ 3 := by
      unfold checkerboardSevenRadialMoment
      rw [div_pow, mul_pow, radial_rpow_eightThird_cube hn']
    _ ≤ n ^ 8 * (a * b ^ 2) / (Real.Gamma n) ^ 3 := by
      gcongr
    _ = _ := by
      unfold checkerboardSevenRadialMoment
      change _ = n ^ (2 : ℝ) * a / Real.Gamma n * (n ^ (3 : ℝ) * b / Real.Gamma n) ^ 2
      rw [Real.rpow_two, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring

/-- The cubed bound computed by the radial verifier, for any end shape.
Use `t = max n 2048 - n` for its exact choice. -/
theorem checkerboardSeven_radial_transport_cube_le {n : ℝ} (hn : 3 < n) (t : ℕ) :
    checkerboardSevenRadialMoment n (8 / 3) ^ 3 ≤
      (n / (n + t)) ^ 8 * checkerboardSevenShapeTransport n (8 / 3) t ^ 3 *
        (checkerboardSevenRadialMoment (n + t) 2 * checkerboardSevenRadialMoment (n + t) 3 ^ 2) := by
  have hn' : 0 < n := by linarith
  have hnt : 3 < n + t := lt_of_lt_of_le hn (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hPos : 0 < n / (n + t) := by positivity
  rw [checkerboardSeven_radial_transport (by norm_num : 0 < (8 / 3 : ℝ)) (by linarith : (8 / 3 : ℝ) < n) t,
    mul_pow, mul_pow, radial_rpow_eightThird_cube hPos]
  exact mul_le_mul_of_nonneg_left (checkerboardSeven_radial_eightThird_cube_le hnt) (by
    apply mul_nonneg (by positivity)
    apply pow_nonneg
    unfold checkerboardSevenShapeTransport
    refine Finset.prod_nonneg fun j _ ↦ div_nonneg (by positivity) ?_
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    linarith)


/-- Integer radial factors simplify to the rational endpoints used by the
shape interpolation at the two adjacent orders. -/
theorem checkerboardSeven_radial_two_three {n : ℝ} (hn : 3 < n) :
    checkerboardSevenRadialMoment n 2 = n ^ 2 / ((n - 1) * (n - 2)) ∧
    checkerboardSevenRadialMoment n 3 = n ^ 3 / ((n - 1) * (n - 2) * (n - 3)) := by
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n - 2 := by linarith
  have h3 : 0 < n - 3 := by linarith
  have hg1 : Real.Gamma n = (n - 1) * Real.Gamma (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by ring, Real.Gamma_add_one h1.ne']
  have hg2 : Real.Gamma (n - 1) = (n - 2) * Real.Gamma (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by ring, Real.Gamma_add_one h2.ne']
  have hg3 : Real.Gamma (n - 2) = (n - 3) * Real.Gamma (n - 3) := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by ring, Real.Gamma_add_one h3.ne']
  constructor
  · rw [checkerboardSevenRadialMoment, Real.rpow_two, hg1, hg2]
    field_simp [h1.ne', h2.ne', (Real.Gamma_pos_of_pos h2).ne']
  · have hr : n ^ (3 : ℝ) = n ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast n 3
    rw [checkerboardSevenRadialMoment, hr, hg1, hg2, hg3]
    field_simp [h1.ne', h2.ne', h3.ne', (Real.Gamma_pos_of_pos h3).ne']

/-- Pairing the angular component of a native Gaussian matrix with any
fixed positive trace-one density has the scaled beta inverse-moment
bound. In particular the density may be the tensor product of the white
and gift densities after those variables are fixed. -/
theorem checkerboardSeven_fixedDensity_angular_inverse_le
    {I : Type*} [Fintype I] [DecidableEq I] {a k : ℕ} (ha : k < a)
    (hI : 1 < Fintype.card I) (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    (∫⁻ x : Sample (Fin a × I),
      ENNReal.ofReal (((Fintype.card I : ℝ) * gaussianWishartNormalizedProbe τ x) ^ (-(k : ℝ)))
      ∂law (Fin a × I)) ≤
      ENNReal.ofReal ((Fintype.card I : ℝ) ^ (-(k : ℝ))) *
        ENNReal.ofReal (Real.Gamma ((a : ℝ) - k) * Real.Gamma (a * Fintype.card I : ℕ) /
          (Real.Gamma a * Real.Gamma ((a * Fintype.card I : ℕ) - (k : ℝ)))) := by
  have hProbe : Measurable (gaussianWishartNormalizedProbe (p := a) τ) :=
    (measurable_gaussianProbeTrace τ).div (measurable_gaussianProbeTrace 1)
  have hNonneg (x : Sample (Fin a × I)) : 0 ≤ gaussianWishartNormalizedProbe τ x := by
    unfold gaussianWishartNormalizedProbe gaussianProbeTrace
    rw [Matrix.one_mul]
    exact div_nonneg (Complex.nonneg_iff.mp (hτ.trace_mul_nonneg (gaussianProbeMatrix_posSemidef x))).1
      (Complex.nonneg_iff.mp (gaussianProbeMatrix_posSemidef x).trace_nonneg).1
  have hPow (x : Sample (Fin a × I)) :
      ENNReal.ofReal (((Fintype.card I : ℝ) * gaussianWishartNormalizedProbe τ x) ^ (-(k : ℝ))) =
      ENNReal.ofReal ((Fintype.card I : ℝ) ^ (-(k : ℝ))) *
        ENNReal.ofReal (gaussianWishartNormalizedProbe τ x ^ (-(k : ℝ))) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (hNonneg x), ENNReal.ofReal_mul (by positivity)]
  simp_rw [hPow]
  rw [lintegral_const_mul _ (hProbe.pow_const _).ennreal_ofReal]
  exact mul_le_mul_of_nonneg_left (gaussianWishartNormalizedProbe_inverse_beta_le ha hI τ hτ htr) zero_le

/-- The no-gift dimer at order eight thirds separates into its native
Gaussian angular variable and precisely the two scalar radial prices
of the certificate. -/
theorem checkerboardSeven_dimer_inverse_factor
    {D a b : ℕ} (hD : 0 < D) (ha : (8 / 3 : ℝ) < ↑(a * D))
    (hb : (8 / 3 : ℝ) < ↑(b * D)) :
    (∫⁻ z : Sample (Fin a × Fin D) × Sample (Fin b × Fin D),
      ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3 : ℝ)))
      ∂(law (Fin a × Fin D)).prod (law (Fin b × Fin D))) =
      ENNReal.ofReal (checkerboardSevenRadialMoment (a * D : ℕ) (8 / 3)) *
        ENNReal.ofReal (checkerboardSevenRadialMoment (b * D : ℕ) (8 / 3)) *
        ∫⁻ z : Sample (Fin a × Fin D) × Sample (Fin b × Fin D),
          ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ (-(8 / 3 : ℝ)))
          ∂(law (Fin a × Fin D)).prod (law (Fin b × Fin D)) := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  have ha' : 0 < a := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    norm_num [h0] at ha
  have hb' : 0 < b := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    norm_num [h0] at hb
  rw [gaussianDimerFrobenius_rpow_lintegral ha' hb']
  have hRad {m : ℕ} (hm : 0 < m) (hq : (8 / 3 : ℝ) < ↑(m * D)) :
      (∫⁻ x : Sample (Fin m × Fin D), ENNReal.ofReal (gaussianWishartRadial x ^ (-(8 / 3 : ℝ)))
        ∂law (Fin m × Fin D)) =
        ENNReal.ofReal (checkerboardSevenRadialMoment (m * D : ℕ) (8 / 3)) := by
    have hd : 0 < m * Fintype.card (Fin D) := by simpa only [Fintype.card_fin] using Nat.mul_pos hm hD
    have hs : 0 < ((m * Fintype.card (Fin D) : ℕ) : ℝ) + -(8 / 3 : ℝ) := by
      rw [Fintype.card_fin]
      linarith
    rw [gaussianWishartRadial_rpow_lintegral hd hs]
    simp only [Fintype.card_fin, neg_neg, ← sub_eq_add_neg, checkerboardSevenRadialMoment, mul_div_assoc]
  rw [hRad ha' ha, hRad hb' hb]


private def radialMajorantNumerator (n : ℝ) : ℝ :=
  (87621172297 / 177147) + (4862698016 / 59049) * n +
      (4672052 / 243) * n ^ 2 + (2994299 / 729) * n ^ 3 +
      (62920 / 81) * n ^ 4 + (3322 / 27) * n ^ 5 +
      (44 / 3) * n ^ 6 + n ^ 7

/-- An explicit upper candidate for the cubed radial inverse moment.
Its coefficients give a supersolution of the exact shape recurrence. -/
def checkerboardSevenRadialMajorant (n : ℝ) : ℝ :=
  radialMajorantNumerator n / n ^ 7

private theorem radialMajorant_step {n : ℝ} (hn : 14 ≤ n) :
    (n / (n + 1)) ^ 8 * (n / (n - 8 / 3)) ^ 3 *
        checkerboardSevenRadialMajorant (n + 1) ≤
      checkerboardSevenRadialMajorant n := by
  let x := n - 14
  have hx : 0 ≤ x := sub_nonneg.mpr hn
  have hn0 : 0 < n := by linarith
  have hp : 0 < n + 1 := by positivity
  have hq : 0 < 3 * n - 8 := by linarith
  have hq' : 0 < n - 8 / 3 := by linarith
  have hPoly :
      27 * n ^ 18 * radialMajorantNumerator (n + 1) ≤
        (n + 1) ^ 15 * (3 * n - 8) ^ 3 * radialMajorantNumerator n := by
    apply sub_nonneg.mp
    have he : n = x + 14 := by unfold x; ring
    rw [he, show (x + 14 + 1) ^ 15 * (3 * (x + 14) - 8) ^ 3 *
        radialMajorantNumerator (x + 14) -
        27 * (x + 14) ^ 18 * radialMajorantNumerator (x + 14 + 1) =
      (857845276090004029978258883048 / 6561) + (524770316447318209634409732916 / 2187) * x +
      (132535289887104745866018172810 / 729) * x ^ 2 + (175583060688641641148671005515 / 2187) * x ^ 3 +
      (1924493530531649320379091485 / 81) * x ^ 4 + (3695691183072225872756564269 / 729) * x ^ 5 +
      (1780571165815620852793970356 / 2187) * x ^ 6 + (73661771296179996575227720 / 729) * x ^ 7 +
      (7177683707968160826685810 / 729) * x ^ 8 + (4982706971520528096137930 / 6561) * x ^ 9 +
      (101596054609993948948957 / 2187) * x ^ 10 + (1635734386054696488937 / 729) * x ^ 11 +
      (555208287458359164145 / 6561) * x ^ 12 + (16020067603610182985 / 6561) * x ^ 13 +
      (1025299383294289525 / 19683) * x ^ 14 + (137231432801022025 / 177147) * x ^ 15 +
      (423617596262891 / 59049) * x ^ 16 + 31161375 * x ^ 17 by
      unfold radialMajorantNumerator
      ring]
    positivity
  have hDen : 0 < n ^ 7 * (n + 1) ^ 15 * (3 * n - 8) ^ 3 := by positivity
  have h := div_le_div_of_nonneg_right hPoly hDen.le
  let d := (n + 1) ^ 15 * (3 * n - 8) ^ 3
  have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hq.ne')
  rw [mul_assoc (n ^ 7) ((n + 1) ^ 15)] at h
  change _ ≤ d * radialMajorantNumerator n / (n ^ 7 * d) at h
  rw [mul_comm d, mul_div_mul_right _ _ hd] at h
  convert h using 1
  · unfold checkerboardSevenRadialMajorant
    field_simp [hn0.ne', hp.ne', hq.ne', hq'.ne']
    ring
  · rfl

private theorem one_le_radialMajorant {n : ℝ} (hn : 0 < n) :
    1 ≤ checkerboardSevenRadialMajorant n := by
  unfold checkerboardSevenRadialMajorant
  apply (le_div_iff₀ (pow_pos hn _)).mpr
  rw [one_mul, radialMajorantNumerator]
  exact le_add_of_nonneg_left (by positivity)

private theorem radialMoment_cube_step {n : ℝ} (hn : 3 < n) :
    checkerboardSevenRadialMoment n (8 / 3) ^ 3 =
      (n / (n + 1)) ^ 8 * (n / (n - 8 / 3)) ^ 3 *
        checkerboardSevenRadialMoment (n + 1) (8 / 3) ^ 3 := by
  have hPos : 0 < n / (n + 1) := by
    have : 0 < n := by linarith
    positivity
  conv_lhs =>
    rw [checkerboardSeven_radial_transport (by norm_num : 0 < (8 / 3 : ℝ))
      (by linarith : (8 / 3 : ℝ) < n) 1, mul_pow, mul_pow]
  simp only [Nat.cast_one, radial_rpow_eightThird_cube hPos, checkerboardSevenShapeTransport,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, add_zero, one_mul]

private theorem radialMajorant_ratio_step {n : ℝ} (hn : 14 ≤ n) :
    checkerboardSevenRadialMoment n (8 / 3) ^ 3 / checkerboardSevenRadialMajorant n ≤
      checkerboardSevenRadialMoment (n + 1) (8 / 3) ^ 3 / checkerboardSevenRadialMajorant (n + 1) := by
  have hn0 : 0 < n := by linarith
  have hB : 0 < checkerboardSevenRadialMajorant n :=
    zero_lt_one.trans_le (one_le_radialMajorant hn0)
  have hB' : 0 < checkerboardSevenRadialMajorant (n + 1) :=
    zero_lt_one.trans_le (one_le_radialMajorant (by positivity))
  have hC : 0 ≤ checkerboardSevenRadialMoment (n + 1) (8 / 3) ^ 3 := by
    have hShape : 0 < n + 1 - 8 / 3 := by linarith
    unfold checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos hShape, Real.Gamma_pos_of_pos (show 0 < n + 1 by positivity)]
  rw [radialMoment_cube_step (by linarith : 3 < n),
    div_le_div_iff₀ hB hB']
  convert mul_le_mul_of_nonneg_right (radialMajorant_step hn) hC using 1 <;> ring

private theorem radialMoment_le_limitComparator {n : ℝ} (hn : 14 ≤ n) :
    checkerboardSevenRadialMoment n (8 / 3) ^ 3 / checkerboardSevenRadialMajorant n ≤
      (((1 - n⁻¹) ^ 3 * (1 - 2 * n⁻¹) ^ 3 * (1 - 3 * n⁻¹) ^ 2))⁻¹ := by
  have hn0 : 0 < n := by linarith
  have hC : 0 ≤ checkerboardSevenRadialMoment n (8 / 3) ^ 3 := by
    have hShape : 0 < n - 8 / 3 := by linarith
    unfold checkerboardSevenRadialMoment
    positivity [Real.Gamma_pos_of_pos hShape, Real.Gamma_pos_of_pos hn0]
  calc
    _ ≤ checkerboardSevenRadialMoment n (8 / 3) ^ 3 :=
      div_le_self hC (one_le_radialMajorant hn0)
    _ ≤ checkerboardSevenRadialMoment n 2 * checkerboardSevenRadialMoment n 3 ^ 2 :=
      checkerboardSeven_radial_eightThird_cube_le (by linarith)
    _ = _ := by
      rw [(checkerboardSeven_radial_two_three (by linarith : 3 < n)).1,
        (checkerboardSeven_radial_two_three (by linarith : 3 < n)).2]
      have h1 : n - 1 ≠ 0 := by linarith
      have h2 : n - 2 ≠ 0 := by linarith
      have h3 : n - 3 ≠ 0 := by linarith
      field_simp [hn0.ne', h1, h2, h3]

/-- A closed rational upper bound for the cubed Gaussian radius at
order eight thirds, useful without a large shape product. -/
theorem checkerboardSeven_radial_cube_le_majorant {n : ℝ} (hn : 14 ≤ n) :
    checkerboardSevenRadialMoment n (8 / 3) ^ 3 ≤ checkerboardSevenRadialMajorant n := by
  let f (u : ℝ) := ((1 - u) ^ 3 * (1 - 2 * u) ^ 3 * (1 - 3 * u) ^ 2)⁻¹
  let g (r : ℝ) :=
    checkerboardSevenRadialMoment r (8 / 3) ^ 3 / checkerboardSevenRadialMajorant r
  have hGrow : ∀ t : ℕ, g n ≤ g (n + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact ih.trans (radialMajorant_ratio_step (hn.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hBound (t : ℕ) : g n ≤ f ((n + t)⁻¹) := by
    exact (hGrow t).trans (radialMoment_le_limitComparator (hn.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hf0 : ContinuousAt f 0 := by
    unfold f
    apply ContinuousAt.inv₀
    · fun_prop
    · norm_num
  have ht : Tendsto (fun t : ℕ ↦ (n + t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun t : ℕ ↦ le_add_of_nonneg_left (by linarith : 0 ≤ n))
      (tendsto_natCast_atTop_atTop : Tendsto (fun t : ℕ ↦ (t : ℝ)) atTop atTop))
  have hLim : Tendsto (fun t : ℕ ↦ f ((n + t)⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, f, mul_zero, sub_zero, one_pow, mul_one, inv_one] using hf0.tendsto.comp ht
  have hLe := ge_of_tendsto' hLim hBound
  have hPos : 0 < checkerboardSevenRadialMajorant n :=
    zero_lt_one.trans_le (one_le_radialMajorant (by linarith))
  exact (div_le_one₀ hPos).mp hLe

private theorem radial_endpoint_of_majorant {n : ℕ} {c : ℚ} (hn : 14 ≤ n) (hc : 0 ≤ c)
    (hbound : checkerboardSevenRadialMajorant n ≤ (c : ℝ) ^ 3) :
    (∫⁻ x : Sample (Fin n), ENNReal.ofReal (gaussianColumnMean x ^ (-(8 / 3 : ℝ))) ∂law (Fin n)) ≤
      ENNReal.ofReal (c : ℝ) := by
  have hn' : (14 : ℝ) ≤ n := by exact_mod_cast hn
  have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  rw [checkerboardSeven_gaussianColumnMean_inverse_exact (by norm_num : 0 < (8 / 3 : ℝ)) (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  have h3 := pow_lt_pow_left₀ h hc' (by decide : 3 ≠ 0)
  exact (not_lt_of_ge ((checkerboardSeven_radial_cube_le_majorant hn').trans hbound)) h3

/-- All six no-gift singleton rows in the seven-dimensional routing table
follow from the law of the original normalized Gaussian column. -/
theorem checkerboardSeven_gaussianSingleton_noGifts_endpoint (b : CheckerboardSevenBlock)
    (hSingle : b.internalEdge = 0) :
    (∫⁻ x : Sample (Fin b.rows),
      ENNReal.ofReal (gaussianColumnMean x ^ (-(8 / 3 : ℝ))) ∂law (Fin b.rows)) ≤
      ENNReal.ofReal (checkerboardSevenInverseEndpoint b 0 : ℝ) := by
  cases b with
  | inl i =>
    fin_cases i
    · change _ ≤ ENNReal.ofReal (((11073758 : ℚ) / 10 ^ 7 : ℚ) : ℝ)
      exact radial_endpoint_of_majorant (n := 49) (by decide) (by norm_num) (by
        norm_num [checkerboardSevenRadialMajorant, radialMajorantNumerator])
    · change _ ≤ ENNReal.ofReal (((10144003 : ℚ) / 10 ^ 7 : ℚ) : ℝ)
      exact radial_endpoint_of_majorant (n := 343) (by decide) (by norm_num) (by
        norm_num [checkerboardSevenRadialMajorant, radialMajorantNumerator])
    · change _ ≤ ENNReal.ofReal (((10020393 : ℚ) / 10 ^ 7 : ℚ) : ℝ)
      exact radial_endpoint_of_majorant (n := 2401) (by decide) (by norm_num) (by
        norm_num [checkerboardSevenRadialMajorant, radialMajorantNumerator])
  | inr b =>
    cases b with
    | inl i =>
      fin_cases i
      · change _ ≤ ENNReal.ofReal (((10517261 : ℚ) / 10 ^ 7 : ℚ) : ℝ)
        exact radial_endpoint_of_majorant (n := 98) (by decide) (by norm_num) (by
          norm_num [checkerboardSevenRadialMajorant, radialMajorantNumerator])
      · change _ ≤ ENNReal.ofReal (((10071634 : ℚ) / 10 ^ 7 : ℚ) : ℝ)
        exact radial_endpoint_of_majorant (n := 686) (by decide) (by norm_num) (by
          norm_num [checkerboardSevenRadialMajorant, radialMajorantNumerator])
      · change _ ≤ ENNReal.ofReal (((10010190 : ℚ) / 10 ^ 7 : ℚ) : ℝ)
        exact radial_endpoint_of_majorant (n := 4802) (by decide) (by norm_num) (by
          norm_num [checkerboardSevenRadialMajorant, radialMajorantNumerator])
    | inr d => simp [CheckerboardSevenBlock.internalEdge] at hSingle

end PEPSProofs.ReadoutBorn
