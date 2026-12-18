import PEPSProofs.ReadoutLargeBond

/-! Monotonicity and exact power comparisons for the real finite-D
readout charges. -/

namespace PEPSProofs.ReadoutBorn

noncomputable section

/-- The bulk factor per site of a noisy four-copy support. -/
def readoutAreaCharge (d q : ℝ) : ℝ :=
  Real.sqrt (purity q) * Real.sqrt (spinCharge (d ^ 2)) * cavityCharge (d ^ 2)

private theorem spinCharge_pos_of_pos {d : ℝ} (hd : 0 < d) : 0 < spinCharge d := by
  unfold spinCharge
  positivity

private theorem inverseFactor_pos {d j : ℝ} (hd : 4 < d) (hj : j ≤ 4) : 0 < 1 - j / d :=
  sub_pos.mpr ((div_lt_one (by linarith)).mpr (hj.trans_lt hd))

private theorem inverseFourth_pos_of_four_lt {d : ℝ} (hd : 4 < d) : 0 < inverseFourth d := by
  unfold inverseFourth
  positivity [inverseFactor_pos hd (show (1 : ℝ) ≤ 4 by norm_num), inverseFactor_pos hd (show (2 : ℝ) ≤ 4 by norm_num),
    inverseFactor_pos hd (show (3 : ℝ) ≤ 4 by norm_num), inverseFactor_pos hd (le_refl 4)]

/-- The deletion charge is positive when all inverse moments are finite. -/
theorem cavityCharge_pos_of_four_lt {d : ℝ} (hd : 4 < d) : 0 < cavityCharge d := by
  unfold cavityCharge
  exact Real.rpow_pos_of_pos (mul_pos (inverseFourth_pos_of_four_lt hd) (inverseFourth_pos_of_four_lt (by linarith))) _

theorem spinCharge_decreases {d e : ℝ} (hd : 0 < d) (hde : d ≤ e) : spinCharge e ≤ spinCharge d := by
  have h (k : ℕ) (c : ℝ) (hc : 0 ≤ c) : c / e ^ k ≤ c / d ^ k :=
    div_le_div_of_nonneg_left hc (pow_pos hd _) (pow_le_pow_left₀ hd.le hde _)
  have h₁ : 6 / e ≤ 6 / d := by simpa only [pow_one] using h 1 6 (by positivity)
  unfold spinCharge
  linarith only [h₁, h 2 10 (by positivity), h 3 4 (by positivity)]

theorem inverseFourth_decreases {d e : ℝ} (hd : 4 < d) (hde : d ≤ e) : inverseFourth e ≤ inverseFourth d := by
  have h (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ 4) : (1 - j / e)⁻¹ ≤ (1 - j / d)⁻¹ :=
    (inv_le_inv₀ (inverseFactor_pos (hd.trans_le hde) hj') (inverseFactor_pos hd hj')).mpr
      (sub_le_sub_left (div_le_div_of_nonneg_left hj (by linarith) hde) 1)
  unfold inverseFourth
  have hNonneg (u j : ℝ) (hu : 4 < u) (hj : j ≤ 4) : 0 ≤ (1 - j / u)⁻¹ :=
    inv_nonneg.mpr (inverseFactor_pos hu hj).le
  have he := hd.trans_le hde
  have hd₁ := hNonneg d 1 hd (by norm_num)
  have hd₂ := hNonneg d 2 hd (by norm_num)
  have hd₃ := hNonneg d 3 hd (by norm_num)
  exact mul_le_mul (mul_le_mul (mul_le_mul (h 1 (by norm_num) (by norm_num)) (h 2 (by norm_num) (by norm_num))
    (hNonneg e 2 he (by norm_num)) hd₁) (h 3 (by norm_num) (by norm_num)) (hNonneg e 3 he (by norm_num))
      (mul_nonneg hd₁ hd₂)) (h 4 (by norm_num) le_rfl) (hNonneg e 4 he le_rfl) (mul_nonneg (mul_nonneg hd₁ hd₂) hd₃)

theorem cavityCharge_decreases {d e : ℝ} (hd : 4 < d) (hde : d ≤ e) : cavityCharge e ≤ cavityCharge d := by
  have hE := inverseFourth_pos_of_four_lt (hd.trans_le hde)
  have hE₂ := inverseFourth_pos_of_four_lt (d := 2 * e) (by linarith)
  have hD := inverseFourth_pos_of_four_lt hd
  unfold cavityCharge
  exact Real.rpow_le_rpow (mul_nonneg hE.le hE₂.le)
    (mul_le_mul (inverseFourth_decreases hd hde) (inverseFourth_decreases (by linarith) (by linarith)) hE₂.le hD.le)
    (by norm_num)

theorem edgeCharge_decreases {d e : ℝ} (hd : 4 < d) (hde : d ≤ e) : edgeCharge e ≤ edgeCharge d := by
  have hd₀ : 0 < d := by linarith
  have hE := hd.trans_le hde
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 4)]
  have hde₂ : d ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hd₀.le hde 2
  have hc := cavityCharge_pos_of_four_lt hd
  have hc₂ := cavityCharge_pos_of_four_lt hd₂
  have hec := cavityCharge_pos_of_four_lt hE
  have hec₂ := cavityCharge_pos_of_four_lt (hd₂.trans_le hde₂)
  have hs := spinCharge_pos_of_pos hd₀
  have hEs := spinCharge_pos_of_pos (hd₀.trans_le hde)
  unfold edgeCharge
  apply (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans
  · exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hd₀) (Real.sqrt_le_sqrt hde)
  · exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow hEs.le (spinCharge_decreases hd₀ hde) (by norm_num))
      (Real.sqrt_le_sqrt (cavityCharge_decreases hd hde)) (Real.sqrt_nonneg _) (Real.rpow_nonneg hs.le _))
        (cavityCharge_decreases hd₂ hde₂) hec₂.le (by positivity)

theorem readoutAreaCharge_decreases {d e q q' : ℝ} (hd : 4 < d) (hde : d ≤ e)
    (hq : q ≤ q') (hq' : q' ≤ 1 / 2) : readoutAreaCharge e q' ≤ readoutAreaCharge d q := by
  have hd₀ : 0 < d := by linarith
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 4)]
  have hde₂ := pow_le_pow_left₀ hd₀.le hde 2
  have hec₂ := cavityCharge_pos_of_four_lt (hd₂.trans_le hde₂)
  have hPur : purity q' ≤ purity q := by
    unfold purity
    have hSq := pow_le_pow_left₀ (show 0 ≤ 1 / 2 - q' by linarith) (show 1 / 2 - q' ≤ 1 / 2 - q by linarith) 2
    nlinarith only [hSq]
  unfold readoutAreaCharge
  exact mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt hPur)
      (Real.sqrt_le_sqrt (spinCharge_decreases (by positivity) hde₂)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (cavityCharge_decreases hd₂ hde₂) hec₂.le (by positivity)

private theorem cavityCharge_pow_four {d : ℝ} (hd : 4 < d) :
    cavityCharge d ^ 4 = inverseFourth d * inverseFourth (2 * d) := by
  have h : 0 ≤ inverseFourth d * inverseFourth (2 * d) :=
    mul_nonneg (inverseFourth_pos_of_four_lt hd).le (inverseFourth_pos_of_four_lt (by linarith)).le
  unfold cavityCharge
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

private theorem sqrt_pow_eight {u : ℝ} (hu : 0 ≤ u) : Real.sqrt u ^ 8 = u ^ 4 := by
  rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt hu]

/-- Clearing the roots in the bulk charge gives rational expressions. -/
theorem readoutAreaCharge_pow_eight {d q : ℝ} (hd : 4 < d) :
    readoutAreaCharge d q ^ 8 = purity q ^ 4 * spinCharge (d ^ 2) ^ 4 *
      (inverseFourth (d ^ 2) * inverseFourth (2 * d ^ 2)) ^ 2 := by
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 4)]
  unfold readoutAreaCharge
  rw [mul_pow, mul_pow, sqrt_pow_eight (by unfold purity; positivity),
    sqrt_pow_eight (spinCharge_pos_of_pos (by linarith : 0 < d ^ 2)).le]
  rw [show cavityCharge (d ^ 2) ^ 8 = (cavityCharge (d ^ 2) ^ 4) ^ 2 by rw [← pow_mul],
    cavityCharge_pow_four hd₂]

/-- Clearing the roots in the edge charge gives a rational expression. -/
theorem edgeCharge_pow_eight {d : ℝ} (hd : 4 < d) :
    edgeCharge d ^ 8 = spinCharge d ^ 2 * (inverseFourth d * inverseFourth (2 * d)) *
      (inverseFourth (d ^ 2) * inverseFourth (2 * d ^ 2)) ^ 2 / d ^ 4 := by
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 4)]
  have hs : 0 ≤ spinCharge d := (spinCharge_pos_of_pos (by linarith : 0 < d)).le
  have hpow : (spinCharge d ^ (1 / 4 : ℝ)) ^ 8 = spinCharge d ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    norm_num
  unfold edgeCharge
  rw [div_pow, mul_pow, mul_pow, hpow, sqrt_pow_eight (cavityCharge_pos_of_four_lt hd).le,
    sqrt_pow_eight (by linarith : 0 ≤ d), cavityCharge_pow_four hd,
    show cavityCharge (d ^ 2) ^ 8 = (cavityCharge (d ^ 2) ^ 4) ^ 2 by rw [← pow_mul],
    cavityCharge_pow_four hd₂]

/-- The original D≥16 and q≥1/16 row also works with the shorter
radius 63/200 and the polygon bound 0.034. -/
theorem finiteD_sixteen_rate_of_polygonBound {d q G : ℝ} (hd : 16 ≤ d) (hq : 1 / 16 ≤ q)
    (hq' : q ≤ 1 / 2) (hG : G ≤ 34 / 1000) :
    readoutAreaCharge d q * (1 + G) * max 1 (edgeCharge d / (63 / 200)) ^ 2 < 99858 / 100000 := by
  have hEdge₀ : edgeCharge 16 < 63 / 200 := by
    apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
    rw [edgeCharge_pow_eight (by norm_num)]
    norm_num [spinCharge, inverseFourth]
  have hEdge : edgeCharge d / (63 / 200) ≤ 1 := (div_le_one (by norm_num)).mpr
    ((edgeCharge_decreases (by norm_num : (4 : ℝ) < 16) hd).trans hEdge₀.le)
  rw [max_eq_left hEdge, one_pow, mul_one]
  have hArea₀ : readoutAreaCharge 16 (1 / 16) * (1 + 34 / 1000) < 99858 / 100000 := by
    apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
    rw [mul_pow, readoutAreaCharge_pow_eight (by norm_num)]
    norm_num [spinCharge, inverseFourth, purity]
  have hd₂ : 4 < d ^ 2 := by nlinarith [sq_nonneg (d - 16)]
  have hc := cavityCharge_pos_of_four_lt hd₂
  have hArea : 0 ≤ readoutAreaCharge d q := by unfold readoutAreaCharge; positivity
  calc
    _ ≤ readoutAreaCharge d q * (1 + 34 / 1000) := mul_le_mul_of_nonneg_left (add_le_add_right hG 1) hArea
    _ ≤ readoutAreaCharge 16 (1 / 16) * (1 + 34 / 1000) :=
      mul_le_mul_of_nonneg_right (readoutAreaCharge_decreases (by norm_num) hd hq hq') (by norm_num)
    _ < _ := hArea₀

end

end PEPSProofs.ReadoutBorn
