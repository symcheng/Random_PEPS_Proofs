import PEPSProofs.ReadoutContourCountPolygons

/-! The three-times perimeter bound changes only the edge charge in
the high-D calculation. The original contour radius still dominates it. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- The extra cavity factor absorbs the greater number of
one-predecessor sites in a closed neighborhood. -/
def wideEdgeCharge (d : ℝ) : ℝ := edgeCharge d * cavityCharge d

private theorem inverseFourth_pos {d : ℝ} (hd : 4 < d) : 0 < inverseFourth d := by
  rw [inverseFourth_eq d hd]
  positivity [show 0 < d by linarith, show 0 < d - 1 by linarith,
    show 0 < d - 2 by linarith, show 0 < d - 3 by linarith, show 0 < d - 4 by linarith]

private theorem cavityCharge_pos {d : ℝ} (hd : 4 < d) : 0 < cavityCharge d := by
  unfold cavityCharge
  exact Real.rpow_pos_of_pos (mul_pos (inverseFourth_pos hd) (inverseFourth_pos (by linarith))) _

private theorem one_le_inverseFourth {d : ℝ} (hd : 4 < d) : 1 ≤ inverseFourth d := by
  have hd₀ : 0 < d := by linarith
  have h (n : ℝ) (hn : 0 ≤ n) (hnd : n < d) : 1 ≤ (1 - n / d)⁻¹ := by
    apply (one_le_inv₀ (sub_pos.mpr ((div_lt_iff₀ hd₀).mpr (by simpa using hnd)))).mpr
    exact sub_le_self _ (div_nonneg hn hd₀.le)
  unfold inverseFourth
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (h 1 (by norm_num) (by linarith)) (h 2 (by norm_num) (by linarith)))
      (h 3 (by norm_num) (by linarith))) (h 4 (by norm_num) hd)

theorem one_le_cavityCharge_of_large {d : ℝ} (hd : 4 < d) : 1 ≤ cavityCharge d := by
  unfold cavityCharge
  exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_inverseFourth hd)
    (one_le_inverseFourth (by linarith))) (by norm_num)

theorem wideEdgeCharge_lt_largeBondPolygonRadius {d : ℝ} (hd : 64 ≤ d) :
    wideEdgeCharge d < largeBondPolygonRadius d := by
  have hd₀ : 0 < d := by linarith
  have hd₂ : 4096 ≤ d ^ 2 := by nlinarith [sq_nonneg (d - 64)]
  have hs : 0 < spinCharge d := by unfold spinCharge; positivity
  have hc : 0 < cavityCharge d := cavityCharge_pos (by linarith)
  have hc₂ : 0 < cavityCharge (d ^ 2) := cavityCharge_pos (by linarith)
  let t := spinCharge d ^ (1 / 4 : ℝ) * Real.sqrt (cavityCharge d) *
    cavityCharge (d ^ 2) * cavityCharge d
  have ht : 0 < t := by dsimp only [t]; positivity
  have hLog : Real.log t ≤ (15 / 2 : ℝ) / d + 4 / d ^ 2 := by
    dsimp only [t]
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul (by positivity) hc₂.ne',
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr hc).ne', Real.log_rpow hs, Real.log_sqrt hc.le]
    have hS := log_spinCharge_le hd₀
    have hC := log_cavityCharge_le hd
    have hC₂ := log_cavityCharge_le (d := d ^ 2) (by linarith)
    simp only [div_eq_mul_inv] at hS hC hC₂ ⊢
    linarith only [hS, hC, hC₂]
  have hNum : (15 / 2 : ℝ) / d + 4 / d ^ 2 < 1 / 5 := by
    have h₁ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 15 / 2 by norm_num) (by norm_num : (0 : ℝ) < 64) hd
    have h₂ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) (by norm_num : (0 : ℝ) < 4096) hd₂
    linarith only [h₁, h₂]
  have hLower : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 4)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hRate : t < 5 / 4 :=
    (Real.log_lt_log_iff ht (by norm_num)).mp ((hLog.trans_lt hNum).trans_le hLower)
  have hEdge : wideEdgeCharge d = t / Real.sqrt d := by
    unfold wideEdgeCharge edgeCharge t
    ring
  rw [hEdge, largeBondPolygonRadius, ← div_div]
  exact div_lt_div_of_pos_right hRate (Real.sqrt_pos.mpr hd₀)

def wideSupportRate (d q Gz : ℝ) : ℝ :=
  (Real.sqrt (purity q) * Real.sqrt (spinCharge (d ^ 2)) * cavityCharge (d ^ 2)) *
    (1 + Gz) * max 1 (wideEdgeCharge d / largeBondPolygonRadius d) ^ 2

theorem wideSupportRate_eq (d q Gz : ℝ) (hd : 64 ≤ d) :
    wideSupportRate d q Gz = supportRate d q Gz := by
  have hRad : 0 < largeBondPolygonRadius d := by
    unfold largeBondPolygonRadius
    have : 0 < d := by linarith
    positivity
  have hWide := (div_le_one hRad).mpr (wideEdgeCharge_lt_largeBondPolygonRadius hd).le
  have hBase := (div_le_one hRad).mpr (largeBond_edgeCharge_lt hd).le
  simp only [wideSupportRate, supportRate, max_eq_left hWide, max_eq_left hBase]

/-- Using the coarser dilation bound still gives the original high-D
decay rate at its original noise threshold. -/
theorem wideSupportRate_lt {d q : ℝ} (hd : 64 ≤ d) (h_decay : 48 ≤ d ^ 2 * decayParameter q) :
    wideSupportRate d q (elementaryPolygonSeries (largeBondPolygonRadius d)) <
      Real.exp (-decayParameter q / 8) := by
  rw [wideSupportRate_eq _ _ _ hd]
  exact largeBond_elementaryPolygonSeries_rate hd h_decay

end PEPSProofs.ReadoutBorn
