import PEPSProofs.LowCornerTypes

/-! Linear upper bound for the inverse moment as a function of the purity. -/

namespace PEPSProofs.LowCorner

def excess (k : ℕ) : ℚ := FrontierFive.inverseSecond k - 1

theorem excess_nonneg {k : ℕ} (hk : 6 ≤ k) : 0 ≤ (excess k : ℝ) := by
  have ha : (6 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [excess, FrontierFive.inverseSecond, Rat.cast_sub, Rat.cast_div,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]
  apply sub_nonneg.mpr
  rw [le_div_iff₀ (mul_pos (by linarith : (0 : ℝ) < k - 1) (by linarith : (0 : ℝ) < k - 2))]
  linarith

theorem inverse_chord {k : ℕ} (hk : 6 ≤ k) {P : ℝ} (hp : 0 ≤ P) (hp' : P ≤ 1) :
    1 / ((1 - P / k) * (1 - 2 * (P / k))) ≤ 1 + (excess k : ℝ) * P := by
  have ha : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hk₁ : (0 : ℝ) < k - 1 := by linarith
  have hk₂ : (0 : ℝ) < k - 2 := by linarith
  have h₁ : P / k < 1 / 2 := (div_lt_div_iff₀ hk₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have h : 0 ≤ P * (1 - P) * (7 * (k : ℝ) ^ 2 - 6 * k - (6 * k - 4) * P) :=
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * k - 4) (sub_nonneg.mpr hp')])
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < 1 - P / k) (by linarith : 0 < 1 - 2 * (P / k)))]
  simp only [excess, FrontierFive.inverseSecond, Rat.cast_sub, Rat.cast_div,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]
  field_simp
  linarith only [h]

end PEPSProofs.LowCorner
