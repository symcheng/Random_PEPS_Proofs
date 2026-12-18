import PEPSProofs.SignedLocalProductProbabilityCost

namespace PEPSProofs.SignedLocalProduct

/-- In the tube construction for `thm:separatorwire`, the multilinear
error over all `5n` sites is at most one eighth of `η = 1/(10t)`. -/
theorem defect_cost (r t : ℕ) (ht : 1 ≤ t) :
    2 * ((1 + 32 * tubeRadius (1 / 100000) r t) ^ (5 * (2 * r + 6)) - 1) ≤
      (1 / (10 * (t : ℝ))) / 8 := by
  let m := 5 * (2 * r + 6)
  let x := 32 * tubeRadius (1 / 100000) r t
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < t := zero_lt_one.trans_le ht'
  have hx : 0 ≤ x := mul_nonneg (by norm_num) (tubeRadius_pos (by norm_num) r t).le
  have hmx : (m : ℝ) * x ≤ 1 / (320 * (t : ℝ)) := by
    unfold m x tubeRadius
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) r, show (0 : ℝ) ≤ (r : ℝ) * t by positivity]
  have hp : (1 + x) ^ m ≤ Real.exp (m * x) := by
    rw [Real.exp_nat_mul, add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) m
  have hmx' : |(m : ℝ) * x| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact hmx.trans ((div_le_one (by positivity : (0 : ℝ) < 320 * t)).mpr (by linarith))
  have he := Real.abs_exp_sub_one_le hmx'
  rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * x)] at he
  change 2 * ((1 + x) ^ m - 1) ≤ _
  rw [show 1 / (10 * (t : ℝ)) / 8 = 4 * (1 / (320 * (t : ℝ))) by ring]
  linarith only [hp, (le_abs_self _).trans he, hmx]

end PEPSProofs.SignedLocalProduct
