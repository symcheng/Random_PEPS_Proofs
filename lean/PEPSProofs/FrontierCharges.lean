module

public import PEPSProofs.FrontierFive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Monotonicity in physical dimension for the charges in
`fd:sec:fullfrontier` at bond dimension five. -/

@[expose] public section

namespace PEPSProofs.FrontierFive

/-- `a = p * 5^c` Gaussian rows after including the separately traced legs. -/
noncomputable def bathRows (p : ℝ) (c : ℕ) : ℝ := p * 5 ^ c

/-- `k = a * 5^s` Gaussian rows after also including the selected legs. -/
noncomputable def allRows (p : ℝ) (s c : ℕ) : ℝ := bathRows p c * 5 ^ s

noncomputable def haarAt (p : ℝ) (s c : ℕ) : ℝ :=
  bathRows p c * 24 ^ s / ((allRows p s c) ^ 2 - 1)

noncomputable def inverseSecondAt (k : ℝ) : ℝ := k ^ 2 / ((k - 1) * (k - 2))

noncomputable def matrixChargeAt (p : ℝ) (s c : ℕ) : ℝ :=
  inverseSecondAt (allRows p s c) * (1 - 1 / 25) ^ s / bathRows p c

noncomputable def scalarChargeAt (p : ℝ) (s c : ℕ) : ℝ :=
  let k := allRows p s c
  inverseSecondAt k * (1 + 2 / k) * haarAt p s c / k

private theorem invSecond_factor {k : ℝ} (hk : 2 < k) :
    inverseSecondAt k = (1 + 1 / (k - 1)) * (1 + 2 / (k - 2)) := by
  have h₁ : k - 1 ≠ 0 := by linarith
  have h₂ : k - 2 ≠ 0 := by linarith
  unfold inverseSecondAt
  field_simp
  ring

private theorem invSecond_decreases {k l : ℝ} (hk : 2 < k) (hkl : k ≤ l) :
    inverseSecondAt l ≤ inverseSecondAt k := by
  rw [invSecond_factor hk, invSecond_factor (hk.trans_le hkl)]
  have h₁ := one_div_le_one_div_of_le (show 0 < k - 1 by linarith) (sub_le_sub_right hkl 1)
  have h₂ := one_div_le_one_div_of_le (show 0 < k - 2 by linarith) (sub_le_sub_right hkl 2)
  have hk₁ : 0 < k - 1 := by linarith
  have hl₂ : 0 < l - 2 := by linarith
  rw [show (2 : ℝ) / (l - 2) = 2 * (1 / (l - 2)) by ring,
    show (2 : ℝ) / (k - 2) = 2 * (1 / (k - 2)) by ring]
  gcongr

private theorem rows_gt_two {p : ℝ} {s : ℕ} (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    2 < allRows p s c := by
  have hp' : 0 ≤ p := by linarith
  have hc : 1 ≤ (5 : ℝ) ^ c := one_le_pow₀ (by norm_num)
  have h₁ : p ≤ bathRows p c := by
    simpa [bathRows] using mul_le_mul_of_nonneg_left hc hp'
  have h₂ : (5 : ℝ) ≤ 5 ^ s := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hs)
  unfold allRows
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (hp'.trans h₁), hp.trans h₁]

private theorem haar_rewrite {p : ℝ} {s : ℕ} (hp : 2 ≤ p) (hs : 0 < s) (c : ℕ) :
    haarAt p s c = 24 ^ s / ((5 : ℝ) ^ s * (allRows p s c - (allRows p s c)⁻¹)) := by
  let k := allRows p s c
  change bathRows p c * 24 ^ s / (k ^ 2 - 1) = 24 ^ s / (5 ^ s * (k - k⁻¹))
  have hk : 2 < k := rows_gt_two hp hs c
  have hk' : k ≠ 0 := by linarith
  have hsq : 0 < k ^ 2 - 1 := by nlinarith
  have hinv : 0 < k - k⁻¹ := by
    apply sub_pos.mpr
    rw [inv_eq_one_div, div_lt_iff₀ (by linarith : 0 < k)]
    nlinarith
  rw [div_eq_div_iff (ne_of_gt hsq) (ne_of_gt (mul_pos (by positivity) hinv))]
  have hprod : bathRows p c * 5 ^ s = k := rfl
  calc
    _ = (bathRows p c * 5 ^ s) * (24 ^ s * (k - k⁻¹)) := by ring
    _ = _ := by rw [hprod]; field_simp

/-- The three charges in the deletion inequality decrease as the physical
dimension increases, at every root or spectator having a selected leg. -/
theorem charges_decrease {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) {s : ℕ} (hs : 0 < s) (c : ℕ) :
    haarAt q s c ≤ haarAt p s c ∧
    matrixChargeAt q s c ≤ matrixChargeAt p s c ∧
    scalarChargeAt q s c ≤ scalarChargeAt p s c := by
  have hbath : bathRows p c ≤ bathRows q c :=
    mul_le_mul_of_nonneg_right hpq (by positivity)
  have hbath_pos : 0 < bathRows p c := by unfold bathRows; positivity
  have hbath_qpos : 0 < bathRows q c := hbath_pos.trans_le hbath
  have hkp := rows_gt_two hp hs c
  have hkq := rows_gt_two (hp.trans hpq) hs c
  have hrows : allRows p s c ≤ allRows q s c :=
    mul_le_mul_of_nonneg_right hbath (by positivity)
  have hInv := invSecond_decreases hkp hrows
  have hhaar : haarAt q s c ≤ haarAt p s c := by
    rw [haar_rewrite (hp.trans hpq) hs, haar_rewrite hp hs]
    have hkpos : 0 < allRows p s c := by linarith
    have hki := (inv_le_inv₀ (by linarith : 0 < allRows q s c) hkpos).mpr hrows
    refine div_le_div_of_nonneg_left (by positivity) ?_
      (mul_le_mul_of_nonneg_left (sub_le_sub hrows hki) (by positivity))
    refine mul_pos (by positivity) (sub_pos.mpr ?_)
    rw [inv_eq_one_div, div_lt_iff₀ hkpos]
    nlinarith
  have hInv_q : 0 ≤ inverseSecondAt (allRows q s c) := by
    unfold inverseSecondAt
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hhaar_q : 0 ≤ haarAt q s c := by
    unfold haarAt
    exact div_nonneg (mul_nonneg hbath_qpos.le (by positivity)) (by nlinarith)
  have hInv_p := hInv_q.trans hInv
  have hhaar_p := hhaar_q.trans hhaar
  have hkp_pos : 0 < allRows p s c := by linarith
  have hkq_pos : 0 < allRows q s c := by linarith
  refine ⟨hhaar, ?_, ?_⟩
  · unfold matrixChargeAt
    gcongr
  · dsimp only [scalarChargeAt]
    have hnum : 2 / allRows q s c ≤ 2 / allRows p s c :=
      div_le_div_of_nonneg_left (by norm_num) hkp_pos hrows
    gcongr

theorem charges_at_two (s c : ℕ) :
    haarAt 2 s c = (haar s c : ℝ) ∧
    matrixChargeAt 2 s c = (matrixCharge s c : ℝ) ∧
    scalarChargeAt 2 s c = (scalarCharge s c : ℝ) := by
  norm_num [haarAt, bathRows, allRows, inverseSecondAt, matrixChargeAt, scalarChargeAt,
    haar, inverseSecond, matrixCharge, scalarCharge]

end PEPSProofs.FrontierFive
