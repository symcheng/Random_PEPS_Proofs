import PEPSProofs.ReadoutDeletionEightDimerRemainder

/-! For the two small D = 9 endpoint shapes it suffices to compute ten positive
angular moments and use one integer inverse moment from the Beta bound. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

def polynomial (x : ℝ) : ℝ := readoutDimerTaylor 4 x + 15000 * (1 - x) ^ 10

theorem fourth_remainder {x : ℝ} (hx : 0 < x) :
    (x ^ 4)⁻¹ = readoutDimerTaylor 4 x + (1 - x) ^ 10 *
      ((x ^ 4)⁻¹ + 10 * (x ^ 3)⁻¹ + 55 * (x ^ 2)⁻¹ + 220 * x⁻¹) := by
  norm_num [readoutDimerTaylor, Finset.sum_range_succ, Nat.choose]
  field_simp
  ring

theorem small_inverse {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 8) :
    (x ^ 4)⁻¹ ≤ 2048 + (x ^ 15)⁻¹ / (2 * 8 ^ 11) := by
  have hy : 1 ≤ x⁻¹ / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), one_mul, le_inv_comm₀ (by norm_num) hx]
    simpa only [one_div] using h
  have hp := pow_le_pow_right₀ hy (by decide : 8 ≤ 15)
  have hs := sq_nonneg ((x⁻¹ / 8) ^ 4 - 1)
  rw [← inv_pow, ← inv_pow]
  linarith only [hp, hs]

theorem regular_inverse {x : ℝ} (h : 1 / 8 ≤ x) : (x ^ 4)⁻¹ ≤ polynomial x := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) h
  have hi : x⁻¹ ≤ 8 := by
    rw [inv_le_comm₀ hx (by norm_num)]
    simpa only [one_div] using h
  rw [fourth_remainder hx, polynomial, mul_comm (15000 : ℝ)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [← inv_pow]
  linarith only [hi, pow_le_pow_left₀ (by positivity) hi 2, pow_le_pow_left₀ (by positivity) hi 3,
    pow_le_pow_left₀ (by positivity) hi 4]

theorem angular_majorant {x : ℝ} (hx : 0 < x) :
    (x ^ 4)⁻¹ ≤ polynomial x + (x ^ 15)⁻¹ / (2 * 8 ^ 11) := by
  rcases le_total (1 / 8) x with h | h
  · exact (regular_inverse h).trans (le_add_of_nonneg_right (by positivity))
  have ht : 0 ≤ readoutDimerTaylor 4 x := by
    have hx' : 0 ≤ 1 - x := by linarith
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8)
    (by linarith : 7 / 8 ≤ 1 - x) 10
  refine (small_inverse hx h).trans (add_le_add ?_ le_rfl)
  unfold polynomial
  linarith only [ht, hpow]

end PEPSProofs.ReadoutBorn.CheckerboardNine
