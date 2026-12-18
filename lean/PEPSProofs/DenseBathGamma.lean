import PEPSProofs.BornTiltRegionCosts
import PEPSProofs.DenseBathRateCertificate

/-! The normalized Gamma moments at the signed eighth-moment endpoints
and the log-convexity comparison used in the dense-bath Hölder estimate. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge)
open scoped BigOperators ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem denseBath_gamma_add_nat {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + m) = Real.Gamma x * ∏ i ∈ Finset.range m, (x + (i : ℝ)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : x + (n : ℝ) ≠ 0),
      ih, Finset.prod_range_succ]
    ring

theorem denseBath_bornGammaMeanMoment_eight {n : ℕ} (hn : 0 < n) :
    bornGammaMeanMoment n 8 = ENNReal.ofReal (denseBathPositiveEighth n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hGamma : Real.Gamma ((n : ℝ) + 8) =
      Real.Gamma n * ∏ i ∈ Finset.range 8, ((n : ℝ) + (i : ℝ)) := by
    simpa using denseBath_gamma_add_nat hn' 8
  have hP : denseBathPositiveEighth n =
      (∏ i ∈ Finset.range 8, ((n : ℝ) + (i : ℝ))) / (n : ℝ) ^ (8 : ℕ) := by
    unfold denseBathPositiveEighth
    calc
      _ = ∏ i ∈ Finset.range 8, ((n : ℝ) + (i : ℝ)) / n :=
        Finset.prod_congr rfl fun i _ ↦ by field_simp [hn'.ne']
      _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  unfold bornGammaMeanMoment
  rw [hP, hGamma, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  field_simp [hn'.ne', (Real.Gamma_pos_of_pos hn').ne']

/-- The normalized inverse moment at any integer order below the shape.
Reflect the factors in the Gamma recurrence to index them from 1 to m. -/
theorem denseBath_bornGammaMeanMoment_neg_nat {m n : ℕ} (hn : m < n) :
    bornGammaMeanMoment n (-(m : ℝ)) =
      ENNReal.ofReal (∏ i ∈ Finset.range m, (1 - (i + 1 : ℕ) / (n : ℝ))⁻¹) := by
  have hn' : (m : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := (Nat.cast_nonneg m).trans_lt hn'
  have hPos := sub_pos.mpr hn'
  have hGamma : Real.Gamma n = Real.Gamma ((n : ℝ) - m) *
      ∏ i ∈ Finset.range m, ((n : ℝ) - (i + 1 : ℕ)) := by
    have h := denseBath_gamma_add_nat hPos m
    rw [sub_add_cancel] at h
    rw [h, ← Finset.prod_range_reflect (fun i ↦ (n : ℝ) - m + i)]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_add, Nat.cast_one]
    ring
  have hFactor (i : ℕ) : (1 - (i + 1 : ℕ) / (n : ℝ)) = ((n : ℝ) - (i + 1 : ℕ)) / n := by
    field_simp [hn₀.ne']
  have hFactors : 0 < ∏ i ∈ Finset.range m, ((n : ℝ) - (i + 1 : ℕ)) := by
    refine Finset.prod_pos fun i hi ↦ sub_pos.mpr ?_
    have hI := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact (show ((i + 1 : ℕ) : ℝ) ≤ m by exact_mod_cast hI).trans_lt hn'
  simp only [bornGammaMeanMoment, hFactor, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range, inv_div, ← sub_eq_add_neg, hGamma, Real.rpow_neg hn₀.le, Real.rpow_natCast]
  congr 1
  field_simp [hn₀.ne', (Real.Gamma_pos_of_pos hPos).ne', hFactors.ne']

theorem denseBath_bornGammaMeanMoment_neg_eight {n : ℕ} (hn : 8 < n) :
    bornGammaMeanMoment n (-8) = ENNReal.ofReal (denseBathInverseEighth n) := by
  simpa [denseBathInverseEighth] using denseBath_bornGammaMeanMoment_neg_nat hn

/-- Interpolate the normalized Gamma moment from order zero to an
arbitrary admissible endpoint using log-convexity of Gamma. -/
theorem denseBath_bornGammaMeanMoment_interpolate {n : ℕ} (hn : 0 < n)
    {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (he : 0 < (n : ℝ) + e) :
    bornGammaMeanMoment n (u * e) ≤ bornGammaMeanMoment n e ^ u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (1 - u) * n + u * ((n : ℝ) + e) = n + u * e := by ring
  have hPos : 0 < (n : ℝ) + u * e := by
    rw [← hL]
    rcases eq_or_lt_of_le hu with rfl | h
    · simpa using hn'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu') hn'.le) (mul_pos h he)
  have hConv := Real.convexOn_log_Gamma.2 hn' he
    (sub_nonneg.mpr hu') hu (show 1 - u + u = 1 by ring)
  simp only [Function.comp_apply, smul_eq_mul, hL] at hConv
  have hG := Real.Gamma_pos_of_pos hn'
  have hE := Real.Gamma_pos_of_pos he
  have hU := Real.Gamma_pos_of_pos hPos
  have hPowE := Real.rpow_pos_of_pos hn' e
  have hPowU := Real.rpow_pos_of_pos hn' (u * e)
  unfold bornGammaMeanMoment
  rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hE.le (mul_nonneg hPowE.le hG.le)) hu]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.log_le_log_iff (div_pos hU (mul_pos hPowU hG))
    (Real.rpow_pos_of_pos (div_pos hE (mul_pos hPowE hG)) u)).mp
  rw [Real.log_rpow (div_pos hE (mul_pos hPowE hG)),
    Real.log_div hU.ne' (mul_pos hPowU hG).ne',
    Real.log_div hE.ne' (mul_pos hPowE hG).ne',
    Real.log_mul hPowU.ne' hG.ne', Real.log_mul hPowE.ne' hG.ne',
    Real.log_rpow hn', Real.log_rpow hn']
  linarith only [hConv]

/-- The two signed moment inequalities used after the three local Hölder
exponents are chosen. -/
theorem denseBath_bornGammaMeanMoment_le_eighth {n : ℕ} (hn : 8 < n)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 8) :
    bornGammaMeanMoment n t ≤ ENNReal.ofReal (denseBathPositiveEighth n) ^ (t / 8) ∧
    bornGammaMeanMoment n (-t) ≤ ENNReal.ofReal (denseBathInverseEighth n) ^ (t / 8) := by
  have hn₀ : 0 < n := by omega
  have hn' : (8 : ℝ) < n := by exact_mod_cast hn
  have h₀ : 0 ≤ t / 8 := by positivity
  have h₁ : t / 8 ≤ 1 := by linarith
  have hP := denseBath_bornGammaMeanMoment_interpolate hn₀ h₀ h₁ (e := 8) (by linarith)
  have hB := denseBath_bornGammaMeanMoment_interpolate hn₀ h₀ h₁ (e := -8) (by linarith)
  rw [show t / 8 * 8 = t by ring, denseBath_bornGammaMeanMoment_eight hn₀] at hP
  rw [show t / 8 * -8 = -t by ring, denseBath_bornGammaMeanMoment_neg_eight hn] at hB
  exact ⟨hP, hB⟩

theorem denseBath_positiveEighth_antitone {d e : ℝ} (hd : 0 < d) (hde : d ≤ e) :
    denseBathPositiveEighth e ≤ denseBathPositiveEighth d := by
  have he : 0 < e := hd.trans_le hde
  unfold denseBathPositiveEighth
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
    add_le_add le_rfl (div_le_div_of_nonneg_left (show 0 ≤ (i : ℝ) by positivity) hd hde)

private theorem denseBath_inverseFactor_pos {d : ℝ} (hd : 8 < d) {j : ℕ}
    (hj : j ∈ Finset.range 8) : 0 < 1 - (j + 1 : ℕ) / d := by
  have hd₀ : 0 < d := by linarith
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ 8 := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  exact sub_pos.mpr ((div_lt_one hd₀).mpr (hj'.trans_lt hd))

theorem denseBath_inverseEighth_antitone {d e : ℝ} (hd : 8 < d) (hde : d ≤ e) :
    denseBathInverseEighth e ≤ denseBathInverseEighth d := by
  have he := hd.trans_le hde
  have hd₀ : 0 < d := by linarith
  unfold denseBathInverseEighth
  refine Finset.prod_le_prod₀ (fun _ hi ↦ inv_nonneg.mpr (denseBath_inverseFactor_pos he hi).le) ?_
  intro i hi
  exact inv_anti₀ (denseBath_inverseFactor_pos hd hi)
    (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity : 0 ≤ ((i + 1 : ℕ) : ℝ)) hd₀ hde) 1)

private theorem denseBath_positiveEighth_ge_one {d : ℝ} (hd : 0 < d) :
    1 ≤ denseBathPositiveEighth d := by
  unfold denseBathPositiveEighth
  exact Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)

private theorem denseBath_inverseEighth_ge_one {d : ℝ} (hd : 8 < d) :
    1 ≤ denseBathInverseEighth d := by
  have hd₀ : 0 < d := by linarith
  unfold denseBathInverseEighth
  exact Finset.one_le_prod₀ fun _ hj ↦
    (one_le_inv₀ (denseBath_inverseFactor_pos hd hj)).mpr (sub_le_self _ (by positivity))

/-- Closing more virtual legs can only decrease the local cavity bound. -/
theorem denseBath_cavity_antitone {d e s : ℝ} (hd : 8 < d) (hde : d ≤ e) (hs : 0 ≤ s) :
    denseBathCavity e s ≤ denseBathCavity d s := by
  have he := hd.trans_le hde
  have hd₀ : 0 < d := by linarith
  have he₀ : 0 < e := by linarith
  have hB₀ := zero_le_one.trans (denseBath_inverseEighth_ge_one he)
  have hPe := zero_le_one.trans (denseBath_positiveEighth_ge_one he₀)
  have hPd := zero_le_one.trans (denseBath_positiveEighth_ge_one hd₀)
  have hBe := zero_le_one.trans (denseBath_inverseEighth_ge_one (d := 2 * e) (by linarith))
  have hFull : denseBathInverseEighth (2 * e) ≤ denseBathInverseEighth (2 * d) :=
    denseBath_inverseEighth_antitone (by linarith) (by linarith)
  have hSigned := Real.rpow_le_rpow hB₀ (denseBath_inverseEighth_antitone hd hde)
    (show 0 ≤ s / 4 by positivity)
  have hTilt := Real.rpow_le_rpow (mul_nonneg hPe hBe)
    (mul_le_mul (denseBath_positiveEighth_antitone hd₀ hde) hFull hBe hPd)
    (show (0 : ℝ) ≤ 1 / 8 by norm_num)
  exact mul_le_mul hSigned hTilt (Real.rpow_nonneg (mul_nonneg hPe hBe) _)
    (Real.rpow_nonneg (zero_le_one.trans (denseBath_inverseEighth_ge_one hd)) _)

theorem denseBath_cavity_one_le {d s : ℝ} (hd : 8 < d) (hs : 0 ≤ s) :
    1 ≤ denseBathCavity d s := by
  unfold denseBathCavity
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (denseBath_inverseEighth_ge_one hd) (by positivity))
    (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le
      (denseBath_positiveEighth_ge_one (by linarith))
      (denseBath_inverseEighth_ge_one (by linarith))) (by norm_num))

private theorem denseBath_positiveMoment_pow_le {d n : ℕ} (hd : 8 < d) (hn : d ≤ n)
    {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 8) (hu : 0 ≤ u) :
    bornGammaMeanMoment n t ^ u ≤ ENNReal.ofReal (denseBathPositiveEighth d) ^ ((t / 8) * u) := by
  rw [ENNReal.rpow_mul]
  apply ENNReal.rpow_le_rpow _ hu
  apply (denseBath_bornGammaMeanMoment_le_eighth (hd.trans_le hn) ht ht').1.trans
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (denseBath_positiveEighth_antitone (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hn)))
    (by positivity)

private theorem denseBath_negativeMoment_pow_le {d n : ℕ} (hd : 8 < d) (hn : d ≤ n)
    {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 8) (hu : 0 ≤ u) :
    bornGammaMeanMoment n (-t) ^ u ≤ ENNReal.ofReal (denseBathInverseEighth d) ^ ((t / 8) * u) := by
  rw [ENNReal.rpow_mul]
  apply ENNReal.rpow_le_rpow _ hu
  apply (denseBath_bornGammaMeanMoment_le_eighth (hd.trans_le hn) ht ht').2.trans
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (denseBath_inverseEighth_antitone (by exact_mod_cast hd) (by exact_mod_cast hn))) (by positivity)

private theorem denseBath_ofReal_cavity_rpow {d s l : ℝ} (hd : 8 < d) (hs : 0 ≤ s) (hl : 0 ≤ l) :
    ENNReal.ofReal (denseBathCavity d s) ^ l =
      ENNReal.ofReal (denseBathInverseEighth d) ^ (s / 4 * l) *
        (ENNReal.ofReal (denseBathPositiveEighth d) ^ ((1 / 8) * l) *
          ENNReal.ofReal (denseBathInverseEighth (2 * d)) ^ ((1 / 8) * l)) := by
  have hB := zero_le_one.trans (denseBath_inverseEighth_ge_one hd)
  have hP := zero_le_one.trans (denseBath_positiveEighth_ge_one (d := d) (by linarith))
  have hF := zero_le_one.trans (denseBath_inverseEighth_ge_one (d := 2 * d) (by linarith))
  unfold denseBathCavity
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB _), ← ENNReal.ofReal_rpow_of_nonneg hB (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hP hF) (by norm_num),
    ENNReal.ofReal_mul hP, ENNReal.mul_rpow_of_nonneg _ _ hl,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

theorem denseBath_bornClosedSiteShape_le {p : ℕ} (hp : 1 < p)
    (d : ℕ) (φ : Option (Fin p → ℂ)) :
    d ≤ bornClosedSiteShape d φ := by
  cases φ with
  | some ψ => exact le_rfl
  | none =>
    simpa [bornClosedSiteShape] using Nat.mul_le_mul_right d (by omega : 1 ≤ p)

theorem denseBath_holder_bounds {s : ℝ} (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    0 < l ∧ l ≤ 2 := by
  intro l
  have hden : 0 < 2 - s := by linarith
  exact ⟨div_pos (by norm_num) hden, (div_le_iff₀ hden).mpr (by linarith)⟩

/-- A nonroot deletion whose target uses the current site, with the
paper's Hölder powers (2,4,4). -/
theorem denseBath_threeFactorCost_le {d p : ℕ} (hd : 8 < d) (hp : 1 < p)
    (φ₁ φ₀ : Option (Fin p → ℂ)) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    bornTiltThreeFactorCost d φ₁ φ₀ (2 * s * l) l 2 4 4 ≤
      ENNReal.ofReal (denseBathCavity d s) ^ l := by
  intro l
  obtain ⟨hl, hl₂⟩ := denseBath_holder_bounds hs₁
  have hl' : 0 < l := hl
  have hd₂ : 8 < 2 * d := by omega
  have hFull : 2 * d ≤ p * d := Nat.mul_le_mul_right _ (by omega)
  have hOrd : 2 * s * l * 2 ≤ 8 := by
    have h := mul_le_mul_of_nonneg_right hs₁ hl'.le
    linarith only [h, hl₂]
  have hTarget := denseBath_negativeMoment_pow_le hd (denseBath_bornClosedSiteShape_le hp d φ₁)
    (show 0 ≤ 2 * s * l * 2 by positivity) hOrd (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
  have hPrefix := denseBath_positiveMoment_pow_le hd (denseBath_bornClosedSiteShape_le hp d φ₀)
    (show 0 ≤ l * 4 by positivity) (show l * 4 ≤ 8 by linarith only [hl₂]) (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
  have hBase := denseBath_negativeMoment_pow_le hd₂ hFull
    (show 0 ≤ l * 4 by positivity) (show l * 4 ≤ 8 by linarith only [hl₂]) (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
  rw [show (2 * s * l * 2 / 8 * (2 : ℝ)⁻¹) = s / 4 * l by ring] at hTarget
  rw [show (l * 4 / 8 * (4 : ℝ)⁻¹) = (1 / 8) * l by ring] at hPrefix hBase
  rw [denseBath_ofReal_cavity_rpow (by exact_mod_cast hd) hs hl'.le]
  simpa only [bornTiltThreeFactorCost, bornTiltTwoFactorCost, Nat.cast_mul, Nat.cast_ofNat] using
    (mul_le_mul' hTarget (mul_le_mul' hPrefix hBase))

/-- A nonroot deletion skipped in the target uses only the two tilt
factors. Cauchy–Schwarz gives the same cavity upper bound. -/
theorem denseBath_twoFactorCost_le {d p : ℕ} (hd : 8 < d) (hp : 1 < p)
    (φ₀ : Option (Fin p → ℂ)) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    bornTiltTwoFactorCost d φ₀ l 2 2 ≤ ENNReal.ofReal (denseBathCavity d s) ^ l := by
  intro l
  obtain ⟨hl, hl₂⟩ := denseBath_holder_bounds hs₁
  have hl' : 0 < l := hl
  have hd₂ : 8 < 2 * d := by omega
  have hFull : 2 * d ≤ p * d := Nat.mul_le_mul_right _ (by omega)
  have hPrefix := denseBath_positiveMoment_pow_le hd (denseBath_bornClosedSiteShape_le hp d φ₀)
    (show 0 ≤ l * 2 by positivity) (show l * 2 ≤ 8 by linarith only [hl₂]) (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
  have hBase := denseBath_negativeMoment_pow_le hd₂ hFull
    (show 0 ≤ l * 2 by positivity) (show l * 2 ≤ 8 by linarith only [hl₂]) (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
  rw [show (l * 2 / 8 * (2 : ℝ)⁻¹) = (1 / 8) * l by ring] at hPrefix hBase
  have hB : 1 ≤ ENNReal.ofReal (denseBathInverseEighth d) ^ (s / 4 * l) := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (show 1 ≤ ENNReal.ofReal (denseBathInverseEighth d) by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (denseBath_inverseEighth_ge_one (by exact_mod_cast hd)))
      (show 0 ≤ s / 4 * l by positivity)
  rw [denseBath_ofReal_cavity_rpow (by exact_mod_cast hd) hs hl'.le]
  simpa only [bornTiltTwoFactorCost, Nat.cast_mul, Nat.cast_ofNat, one_mul] using
    (mul_le_mul' hB (mul_le_mul' hPrefix hBase))

/-- The open root uses a finite two-factor Hölder bound with no target
denominator. Its coefficient is uniform over the histories of the root. -/
def denseBathRootPair {p : ℕ} (hp : 1 < p) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    BornDeletionGammaPair p (2 / (2 - s)) := by
  have hDen : 0 < 2 - s := by linarith
  have hl : 1 ≤ (2 : ℝ) / (2 - s) := (le_div_iff₀ hDen).mpr (by linarith)
  have hl' : (2 : ℝ) / (2 - s) < 2 := (div_lt_iff₀ hDen).mpr (by linarith)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact BornDeletionGammaPair.of_one_le_lt hl (hl'.trans_le hp')

def denseBathRootCost {p : ℕ} {l : ℝ} (P : BornDeletionGammaPair p l) : ℝ≥0∞ :=
  max (bornGammaMeanMoment p (l * P.beta)) (bornGammaMeanMoment 1 (l * P.beta)) ^ P.beta⁻¹ *
    bornGammaMeanMoment p (-(l * P.gamma)) ^ P.gamma⁻¹

theorem denseBath_rootCost_lt_top {p : ℕ} {l : ℝ} (P : BornDeletionGammaPair p l) :
    denseBathRootCost P < ⊤ := by
  unfold denseBathRootCost bornGammaMeanMoment
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr P.beta_pos.le)
      (max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne)
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr P.gamma_pos.le) ENNReal.ofReal_ne_top)

theorem denseBath_rootTwoFactorCost_le {p : ℕ} {l : ℝ} (P : BornDeletionGammaPair p l)
    (φ : Option (Fin p → ℂ)) :
    bornTiltTwoFactorCost 1 φ l P.beta P.gamma ≤ denseBathRootCost P := by
  unfold bornTiltTwoFactorCost denseBathRootCost
  rw [Nat.mul_one]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr P.beta_pos.le)
  cases φ with
  | none => simp [bornClosedSiteShape]
  | some ψ => exact le_max_right _ _

section Deletion

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D p : ℕ}

/-- The signed Gamma bound controls each actual nonroot deletion along
the common order, whether the target uses or skips the site. -/
theorem denseBath_cavityStep_ae (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (S : Finset (IncidentEdge G v)) (hS : BornCommonClosed v U S)
    (hd : 8 < D ^ S.card) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let l : ℝ := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U (2 * s * l) l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      ENNReal.ofReal (denseBathCavity (D ^ S.card : ℕ) s) ^ l := by
  intro l
  obtain ⟨hl₀, hl₂⟩ := denseBath_holder_bounds hs₁
  have hDen : 0 < 2 - s := by linarith
  have hl₁ : 1 ≤ l := (le_div_iff₀ hDen).mpr (by linarith)
  have hl : 0 ≤ l := hl₀.le
  have hShape : (8 : ℝ) < (D ^ S.card : ℕ) := by exact_mod_cast hd
  have hFull : (8 : ℝ) < (p * D ^ S.card : ℕ) := by
    have h : (D ^ S.card : ℕ) ≤ p * D ^ S.card :=
      denseBath_bornClosedSiteShape_le hp _ none
    exact hShape.trans_le (by exact_mod_cast h)
  have hp₀ := (zero_lt_one.trans hp).ne'
  by_cases hvX : v ∈ X
  · have hTarget : (8 : ℝ) < bornClosedSiteShape (D ^ S.card) (bornSiteProfile K a v) :=
      hShape.trans_le (by exact_mod_cast denseBath_bornClosedSiteShape_le hp _ (bornSiteProfile K a v))
    have hOrd : 2 * s * l * 2 ≤ 8 := by
      have h := mul_le_mul_of_nonneg_right hs₁ hl
      linarith only [h, hl₂]
    filter_upwards [bornTiltDeletionStep_threeFactor_ae hD hp₀ H K y a X U v hv hvX S hS
      (show 0 ≤ 2 * s * l by positivity) hl (by norm_num : 0 < (2 : ℝ))
      (by norm_num : 0 < (4 : ℝ)) (by norm_num : 0 < (4 : ℝ)) (by norm_num)
      (by linarith only [hl₁]) (hOrd.trans_lt hTarget) (by linarith only [hl₂, hFull])]
      with r hr
    exact hr.trans (denseBath_threeFactorCost_le hd hp (bornSiteProfile K a v) (bornSiteProfile H y v) hs hs₁)
  · filter_upwards [bornTiltDeletionStep_twoFactor_ae hD hp₀ H K y a X U v hv hvX S hS
      (2 * s * l) hl (by norm_num : 0 < (2 : ℝ)) (by norm_num : 0 < (2 : ℝ)) (by norm_num)
      (by linarith only [hl₁]) (by linarith only [hl₂, hFull])] with r hr
    exact hr.trans (denseBath_twoFactorCost_le hd hp (bornSiteProfile H y v) hs hs₁)

/-- At the skipped root, the open-cavity estimate needs only the full
physical Gamma shape (p) in the denominator. -/
theorem denseBath_rootStep_ae (hD : D ≠ 0) (hp : 1 < p)
    (H K : Finset V) (y : H → Fin p) (a : K → Fin p) (X U : Finset V)
    (v : V) (hv : v ∉ U) (hvX : v ∉ X) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    let l : ℝ := 2 / (2 - s)
    ∀ᵐ r ∂gaussianGraphOutsideLaw G D p v,
      (∫⁻ f, bornTiltDeletionWeight H K y a X (insert v U) U (2 * s * l) l
        ((gaussianGraphSplit G D p v).symm (r, f)) ∂gaussianGraphSiteLaw G D p v) ≤
      denseBathRootCost (denseBathRootPair hp hs hs₁) := by
  intro l
  let P := denseBathRootPair hp hs hs₁
  have hl : 0 ≤ l := (denseBath_holder_bounds hs₁.le).1.le
  have hp₀ := (zero_lt_one.trans hp).ne'
  have hR : l * P.gamma < ((p * D ^ (∅ : Finset (IncidentEdge G v)).card : ℕ) : ℝ) := by
    simpa only [Finset.card_empty, pow_zero, Nat.mul_one] using P.negativePower
  filter_upwards [bornTiltDeletionStep_twoFactor_ae hD hp₀ H K y a X U v hv hvX ∅
    (by simp [BornCommonClosed]) (2 * s * l) hl P.beta_pos P.gamma_pos
    P.conjugate P.positivePower hR] with r hr
  exact (by simpa only [Finset.card_empty, pow_zero] using hr :
    _ ≤ bornTiltTwoFactorCost 1 (bornSiteProfile H y v) l P.beta P.gamma).trans
    (denseBath_rootTwoFactorCost_le P (bornSiteProfile H y v))

end Deletion

end PEPSProofs.ReadoutBorn
