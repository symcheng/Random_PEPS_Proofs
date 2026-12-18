import PEPSProofs.SignedLocalProductScores

/-! The sign table in the proof of `thm:signedlocalproducts`. The input
is the two-sided Gram comparison for the selected good tubes. -/

namespace PEPSProofs.SignedLocalProduct

/-- Each ideal tube contributes a constant times the exponential of
the product of its endpoint signs, scaled by the tube slope. -/
theorem ideal_tube_product {t : ℕ} (x y : Fin t → Bool) :
    (∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2) =
      (Real.exp tubeSlope / 2) ^ t * Real.exp (tubeSlope * signInner x y) := by
  calc
    _ = ∏ i, (Real.exp tubeSlope / 2) *
        Real.exp (tubeSlope * (if x i = y i then 1 else -1)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      split
      · rw [mul_one, tubeSlope, add_halves, Real.exp_log (by norm_num)]
        norm_num
      · simp
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum, signInner]

/-- At the paper's tolerance the Gram ratio is positive, and its logarithm
is bounded uniformly over the number of tubes. -/
theorem tube_ratio_log_bound {t : ℕ} (ht : 1 ≤ t) {r : ℝ}
    (hr : (1 - 1 / (10 * (t : ℝ))) ^ t ≤ r ∧ r ≤ (1 + 1 / (10 * (t : ℝ))) ^ t) :
    0 < r ∧ |Real.log r| ≤ 1 := by
  let η : ℝ := 1 / (10 * (t : ℝ))
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : 0 < (t : ℝ) := by linarith
  have hη : η ≤ 1 / 10 := by
    apply (div_le_iff₀ (by positivity : 0 < 10 * (t : ℝ))).mpr
    linarith
  have hmul : (t : ℝ) * η = 1 / 10 := by
    unfold η
    field_simp
  have hlower : 1 / 2 ≤ r := by
    have hb := one_add_mul_le_pow (show -2 ≤ -η by linarith) t
    rw [mul_neg, hmul, ← sub_eq_add_neg] at hb
    exact le_trans (by norm_num) (hb.trans hr.1)
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hlower
  refine ⟨hrpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hp : (0 : ℝ) < 1 / 2 := by norm_num
    exact le_trans (by norm_num) ((Real.one_sub_inv_le_log_of_pos hp).trans
      (Real.log_le_log hp hlower))
  · apply (Real.log_le_log hrpos hr.2).trans
    rw [Real.log_pow]
    have hlog : Real.log (1 + η) ≤ η := by
      simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + η by unfold η; positivity)
    exact (mul_le_mul_of_nonneg_left hlog htpos.le).trans (by rw [hmul]; norm_num)

/-- The Gram comparison gives exactly the exponential representation used
by `accurate_minor_close_scores`, with one constant for the whole sign table. -/
theorem exponential_table_of_tube_ratio {t : ℕ} (ht : 1 ≤ t)
    (Z : (Fin t → Bool) → (Fin t → Bool) → ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hZ : ∀ x y, (1 - 1 / (10 * (t : ℝ))) ^ t ≤
        Z x y / (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2) ∧
        Z x y / (C₀ * ∏ i, if x i = y i then (17 / 16 : ℝ) else 1 / 2) ≤
          (1 + 1 / (10 * (t : ℝ))) ^ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ∃ e : ℝ, |e| ≤ 1 ∧
      Z x y = C * Real.exp (tubeSlope * signInner x y + e) := by
  refine ⟨C₀ * (Real.exp tubeSlope / 2) ^ t, by positivity, ?_⟩
  intro x y
  specialize hZ x y
  rw [ideal_tube_product, ← mul_assoc] at hZ
  obtain ⟨hr, hlog⟩ := tube_ratio_log_bound ht hZ
  refine ⟨_, hlog, ?_⟩
  rw [Real.exp_add, Real.exp_log hr, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

end PEPSProofs.SignedLocalProduct
