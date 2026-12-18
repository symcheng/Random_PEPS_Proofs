import PEPSProofs.ReadoutDeletionNearHalfGamma

/-! Kernel-checked singleton and leaf constants of the D=6 direct
Born deletion proof. -/

open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem inverseFactor_mono {p p' j : ℝ} (h : j < p) (hj : 0 ≤ j) (hp : 0 < p) (hpp : p ≤ p') :
    (1 - j / p')⁻¹ ≤ (1 - j / p)⁻¹ := by
  have hPos : 0 < 1 - j / p := sub_pos.mpr ((div_lt_one hp).mpr h)
  exact inv_anti₀ hPos (sub_le_sub_left (div_le_div_of_nonneg_left hj hp hpp) _)

private theorem gammaSecond_eq_inverse_factors {p : ℝ} (hp : 2 < p) :
    readoutGammaSecond p = (1 - 1 / p)⁻¹ * (1 - 2 / p)⁻¹ := by
  unfold readoutGammaSecond
  field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]

private theorem gammaThird_eq_inverse_factors {p : ℝ} (hp : 3 < p) :
    readoutGammaThird p = (1 - 1 / p)⁻¹ * (1 - 2 / p)⁻¹ * (1 - 3 / p)⁻¹ := by
  unfold readoutGammaThird
  field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith, show p - 2 ≠ 0 by linarith,
    show p - 3 ≠ 0 by linarith]

theorem readoutGammaSecond_decreasing {p p' : ℝ} (hp : 2 < p) (hle : p ≤ p') :
    readoutGammaSecond p' ≤ readoutGammaSecond p := by
  rw [gammaSecond_eq_inverse_factors (hp.trans_le hle), gammaSecond_eq_inverse_factors hp]
  have h1 := inverseFactor_mono (show (1 : ℝ) < p by linarith) (by norm_num) (by linarith) hle
  have h2 := inverseFactor_mono hp (by norm_num) (by linarith) hle
  have hPos (j : ℝ) (h : j < p') : 0 ≤ (1 - j / p')⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr h.le))
  exact mul_le_mul h1 h2 (hPos _ (hp.trans_le hle))
    (inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))))

theorem readoutGammaThird_decreasing {p p' : ℝ} (hp : 3 < p) (hle : p ≤ p') :
    readoutGammaThird p' ≤ readoutGammaThird p := by
  rw [gammaThird_eq_inverse_factors (hp.trans_le hle), gammaThird_eq_inverse_factors hp,
    ← gammaSecond_eq_inverse_factors (show 2 < p' by linarith),
    ← gammaSecond_eq_inverse_factors (show 2 < p by linarith)]
  exact mul_le_mul (readoutGammaSecond_decreasing (by linarith) hle)
    (inverseFactor_mono hp (by norm_num) (by linarith) hle)
    (inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))))
    (by unfold readoutGammaSecond; positivity [show 0 < p - 1 by linarith, show 0 < p - 2 by linarith])

/-- Every fully traced leaf at D≥6 pays at most 1.31. -/
theorem readoutNearHalf_leaf_tariff {D : ℝ} (hD : 6 ≤ D) : readoutGammaSecond (2 * D) ≤ 131 / 100 := by
  refine (readoutGammaSecond_decreasing (p := 12) (by norm_num) (by linarith)).trans ?_
  norm_num [readoutGammaSecond]

/-- Fourth power of the interpolated core multiplier. This form is
rational at the lower corner and checks strictly within the manuscript
tariffs at each possible singleton predecessor count. -/
theorem readoutNearHalf_singleton_tariff_fourth {D : ℝ} (hD : 6 ≤ D)
    (i : ℕ) (hi₀ : 2 ≤ i) (hi₁ : i ≤ 4) :
    readoutGammaSecond (2 * D ^ i) * readoutGammaThird (2 * D ^ i) ^ 2 ≤
      ((5273 / 5000 : ℝ) / (41 / 40) ^ (i - 2)) ^ 4 := by
  have hp : (3 : ℝ) < 2 * (6 : ℝ) ^ i := by
    have h : (1 : ℝ) ≤ 6 ^ i := one_le_pow₀ (by norm_num)
    have h' : (6 : ℝ) ^ 2 ≤ 6 ^ i := pow_le_pow_right₀ (by norm_num) hi₀
    linarith
  have hP : (2 : ℝ) * 6 ^ i ≤ 2 * D ^ i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hD _) (by norm_num)
  have h₂ := readoutGammaSecond_decreasing (by linarith : 2 < 2 * (6 : ℝ) ^ i) hP
  have h₃ := readoutGammaThird_decreasing hp hP
  have hG3 : 0 ≤ readoutGammaThird (2 * D ^ i) := by
    unfold readoutGammaThird
    positivity [show 0 < 2 * D ^ i - 1 by linarith, show 0 < 2 * D ^ i - 2 by linarith,
      show 0 < 2 * D ^ i - 3 by linarith]
  have hG2 : 0 ≤ readoutGammaSecond (2 * (6 : ℝ) ^ i) := by
    unfold readoutGammaSecond
    positivity [show 0 < 2 * (6 : ℝ) ^ i - 1 by linarith, show 0 < 2 * (6 : ℝ) ^ i - 2 by linarith]
  refine (mul_le_mul h₂ (pow_le_pow_left₀ hG3 h₃ 2) (sq_nonneg _) hG2).trans ?_
  interval_cases i <;> norm_num [readoutGammaSecond, readoutGammaThird]

/-- The singleton tariff after conditional Hölder. -/
theorem readoutNearHalf_singleton_tariff {D : ℝ} (hD : 6 ≤ D)
    (i : ℕ) (hi₀ : 2 ≤ i) (hi₁ : i ≤ 4) :
    ((ENNReal.ofReal (readoutGammaSecond (2 * D ^ i)) ^ (1 / 3 : ℝ)) *
      (ENNReal.ofReal (readoutGammaThird (2 * D ^ i)) ^ (2 / 3 : ℝ))) ^ (3 / 4 : ℝ) ≤
        ENNReal.ofReal ((5273 / 5000 : ℝ) / (41 / 40) ^ (i - 2)) := by
  let p := 2 * D ^ i
  let a := readoutGammaSecond p
  let b := readoutGammaThird p
  let c := (5273 / 5000 : ℝ) / (41 / 40) ^ (i - 2)
  have hD₁ : 1 ≤ D := by linarith
  have hPow : D ^ (2 : ℕ) ≤ D ^ i := pow_le_pow_right₀ hD₁ hi₀
  have hp : 3 < p := by unfold p; nlinarith
  have ha : 0 ≤ a := by
    unfold a readoutGammaSecond
    positivity [show 0 < p - 1 by linarith, show 0 < p - 2 by linarith]
  have hb : 0 ≤ b := by
    unfold b readoutGammaThird
    positivity [show 0 < p - 1 by linarith, show 0 < p - 2 by linarith, show 0 < p - 3 by linarith]
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ = (ENNReal.ofReal (a * b ^ 2)) ^ (1 / 4 : ℝ) := by
      change (ENNReal.ofReal a ^ (1 / 3 : ℝ) * ENNReal.ofReal b ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) = _
      rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_pow hb, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (ENNReal.ofReal (c ^ 4)) ^ (1 / 4 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (readoutNearHalf_singleton_tariff_fourth hD i hi₀ hi₁)) (by norm_num)
    _ = ENNReal.ofReal c := by
      rw [ENNReal.ofReal_pow hc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (↑(4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one]

end PEPSProofs.ReadoutBorn
