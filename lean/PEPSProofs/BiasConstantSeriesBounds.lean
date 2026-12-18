import PEPSProofs.BiasConstantSeries

/-! Rational certificates for the bracket in `bias:lem:meaninverse`.
Only the first fourteen coefficients are needed. -/

noncomputable section

namespace PEPSProofs.BiasConstant.Series

theorem slope_left : 0 ≤ slope 13 2.9043 := by
  norm_num [slope, loss, Finset.sum_range_succ, coeff]

theorem loss_right : 3 / 2 ≤ loss 9 2.9044 := by
  norm_num [loss, Finset.sum_range_succ, coeff]

theorem exp_left : 18.251 ≤ Real.exp 2.9043 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The polynomial plus one more copy of its last term covers all future
terms, since their successive ratios are bounded by 1/2. -/
private theorem poly_envelope {n : ℕ} (hn : 13 ≤ n) :
    poly n 2.9044 + coeff n * 2.9044 ^ n ≤ 2.845 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [poly, Finset.sum_range_succ, coeff]
  | succ n hn ih =>
    have hc := coeff_nonneg n
    have hratio : 2 * coeff (n + 1) * 2.9044 ≤ coeff n := by
      rw [coeff]
      have h : (13 : ℝ) ≤ n := by exact_mod_cast hn
      have h' : 2 * ((n : ℝ) + 1 / 2) * 2.9044 ≤ ((n : ℝ) + 1) * (n + 2) := by
        nlinarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h' hc]
    have hadd : poly (n + 1) 2.9044 = poly n 2.9044 + coeff (n + 1) * 2.9044 ^ (n + 1) :=
      Finset.sum_range_succ _ _
    rw [hadd, pow_succ]
    linarith [mul_le_mul_of_nonneg_right hratio (show 0 ≤ (2.9044 : ℝ) ^ n by positivity)]

private theorem numeric_bound :
    Real.sqrt Real.pi * 2.9044 ^ (3 / 2 : ℝ) * (18.251 : ℝ)⁻¹ * 2.845 ≤ 1.368 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    ← Real.rpow_mul_natCast (by norm_num)]
  norm_num
  linarith [Real.pi_lt_d4]

theorem value_bracket {n : ℕ} (hn : 13 ≤ n) {x : ℝ} (hl : 2.9043 ≤ x)
    (hu : x ≤ 2.9044) : value n x ≤ 1.368 := by
  have hx : 0 ≤ x := by linarith
  have hp : 0 ≤ poly n x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (coeff_nonneg _) (pow_nonneg hx i)
  have hs : poly n x ≤ 2.845 := by
    refine le_trans (b := poly n 2.9044) ?_ ?_
    · exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu i) (coeff_nonneg _)
    · have hc := coeff_nonneg n
      exact (le_add_of_nonneg_right (by positivity)).trans (poly_envelope hn)
  have he : Real.exp (-x) ≤ (18.251 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (exp_left.trans (Real.exp_le_exp.mpr hl))
  unfold value
  refine le_trans ?_ numeric_bound
  gcongr

end PEPSProofs.BiasConstant.Series
