import PEPSProofs.ReadoutRate

/-! The large-bond support base is below the paper's exponential rate
whenever the stated polygon majorant applies. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

def largeBondPolygonRadius (d : ℝ) : ℝ := 5 / (4 * Real.sqrt d)

def edgeCharge (d : ℝ) : ℝ :=
  (spinCharge d ^ (1 / 4 : ℝ) * Real.sqrt (cavityCharge d) * cavityCharge (d ^ 2)) / Real.sqrt d

def supportRate (d q Gz : ℝ) : ℝ :=
  (Real.sqrt (purity q) * Real.sqrt (spinCharge (d ^ 2)) * cavityCharge (d ^ 2)) *
    (1 + Gz) * max 1 (edgeCharge d / largeBondPolygonRadius d) ^ 2

private theorem spinCharge_pos {d : ℝ} (hd : 0 < d) : 0 < spinCharge d := by
  unfold spinCharge
  positivity

private theorem cavityCharge_pos {d : ℝ} (hd : 4 < d) : 0 < cavityCharge d := by
  have h₁ : 0 < d - 1 := by linarith
  have h₂ : 0 < d - 2 := by linarith
  have h₃ : 0 < d - 3 := by linarith
  have h₄ : 0 < d - 4 := by linarith
  have h₅ : 0 < 2 * d - 1 := by linarith
  have h₆ : 0 < 2 * d - 2 := by linarith
  have h₇ : 0 < 2 * d - 3 := by linarith
  have h₈ : 0 < 2 * d - 4 := by linarith
  rw [cavityCharge, inverseFourth_eq d hd, inverseFourth_eq (2 * d) (by linarith)]
  positivity

theorem largeBond_edgeCharge_lt {d : ℝ} (hd : 64 ≤ d) : edgeCharge d < largeBondPolygonRadius d := by
  have hd0 : 0 < d := by linarith
  have hd2 : (4096 : ℝ) ≤ d ^ 2 := by nlinarith [sq_nonneg (d - 64)]
  have hspin := spinCharge_pos hd0
  have hspow := Real.rpow_pos_of_pos hspin (1 / 4 : ℝ)
  have hc := cavityCharge_pos (d := d) (by linarith)
  have hc2 := cavityCharge_pos (d := d ^ 2) (by linarith)
  have hlog : Real.log (spinCharge d ^ (1 / 4 : ℝ) * Real.sqrt (cavityCharge d) * cavityCharge (d ^ 2)) ≤
      (7 / 2 : ℝ) / d + 4 / d ^ 2 := by
    rw [Real.log_mul (mul_ne_zero hspow.ne' (Real.sqrt_pos.mpr hc).ne') hc2.ne',
      Real.log_mul hspow.ne' (Real.sqrt_pos.mpr hc).ne', Real.log_rpow hspin, Real.log_sqrt hc.le]
    have h₁ := log_spinCharge_le hd0
    have h₂ := log_cavityCharge_le hd
    have h₃ := log_cavityCharge_le (d := d ^ 2) (by linarith)
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    linarith only [h₁, h₂, h₃]
  have h_num : (7 / 2 : ℝ) / d + 4 / d ^ 2 < 1 / 5 := by
    have h₁ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7 / 2 by norm_num) (by norm_num : (0 : ℝ) < 64) hd
    have h₂ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) (by norm_num : (0 : ℝ) < 4096) hd2
    linarith only [h₁, h₂]
  have h_lower : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 4 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have h_strict := (hlog.trans_lt h_num).trans_le h_lower
  have h_rad : largeBondPolygonRadius d = (5 / 4) / Real.sqrt d := by
    rw [largeBondPolygonRadius, div_div]
  rw [edgeCharge, h_rad, div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hd0)]
  exact (Real.log_lt_log_iff (by positivity) (by norm_num)).mp h_strict

/-- The numerical large-bond estimate after the polygon sum is bounded.
The variables `Gz` and `d` are the polygon sum and bond dimension. -/
theorem largeBond_supportRate_lt {d q Gz : ℝ} (hd : 64 ≤ d) (hG0 : 0 ≤ Gz)
    (hG : Gz ≤ 2 * largeBondPolygonRadius d ^ 4) (h_decay : 48 ≤ d ^ 2 * decayParameter q) :
    supportRate d q Gz < Real.exp (-decayParameter q / 8) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 64 ≤ d ^ 2 := by nlinarith [sq_nonneg (d - 64)]
  have h_rad : 0 < largeBondPolygonRadius d := by unfold largeBondPolygonRadius; positivity
  have h_t : edgeCharge d / largeBondPolygonRadius d ≤ 1 :=
    (div_le_one h_rad).mpr (largeBond_edgeCharge_lt hd).le
  rw [supportRate, max_eq_left h_t, one_pow, mul_one]
  have h_p : 0 < purity q := by unfold purity; nlinarith [sq_nonneg (q - 1 / 2)]
  have h_s := spinCharge_pos (d := d ^ 2) (by positivity)
  have h_c := cavityCharge_pos (d := d ^ 2) (by linarith)
  have h_p' := Real.sqrt_pos.mpr h_p
  have h_s' := Real.sqrt_pos.mpr h_s
  have h_G' : 0 < 1 + Gz := by linarith
  let rate := (Real.sqrt (purity q) * Real.sqrt (spinCharge (d ^ 2)) * cavityCharge (d ^ 2)) * (1 + Gz)
  change rate < _
  have h_rate : 0 < rate := by unfold rate; positivity
  have hG' : Gz ≤ (5 : ℝ) / d ^ 2 := by
    have hz : 2 * largeBondPolygonRadius d ^ 4 = (2 * (5 / 4 : ℝ) ^ 4) / d ^ 2 := by
      rw [largeBondPolygonRadius, div_pow, mul_pow]
      rw [show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring, Real.sq_sqrt hd0.le]
      ring
    refine hG.trans ?_
    rw [hz, div_le_div_iff_of_pos_right (sq_pos_of_pos hd0)]
    norm_num
  have hLog : Real.log rate ≤ -decayParameter q / 2 + 12 / d ^ 2 := by
    unfold rate
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero h_p'.ne' h_s'.ne') h_c.ne') h_G'.ne',
      Real.log_mul (mul_ne_zero h_p'.ne' h_s'.ne') h_c.ne', Real.log_mul h_p'.ne' h_s'.ne',
      Real.log_sqrt h_p.le, Real.log_sqrt h_s.le, decayParameter]
    have h₁ := log_spinCharge_le (show 0 < d ^ 2 by positivity)
    have h₂ := log_cavityCharge_le hd2
    have h₃ := Real.log_le_sub_one_of_pos h_G'
    simp only [div_eq_mul_inv] at h₁ h₂ hG' ⊢
    linarith only [h₁, h₂, h₃, hG']
  have hlog' := largeBond_log_rate_le hd h_decay hLog
  have h_decay_pos : 0 < decayParameter q := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) h]
  have h_lt : Real.log rate < -decayParameter q / 8 := by linarith
  exact (Real.log_lt_log_iff h_rate (Real.exp_pos _)).mp (by simpa only [Real.log_exp] using h_lt)

end PEPSProofs.ReadoutBorn
