import PEPSProofs.ReadoutWickEightSymmetry

/-! Integer comparisons used by the manuscript's bond-dimension-six rows. -/

open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem wickEightSpinLength_le_seven (s : WickEightSpin) : wickSpinLength s ≤ 7 := by
  by_cases hs : s = 1
  · simp [hs, wickSpinLength]
  have hcy := Equiv.Perm.card_cycleType_pos.mpr hs
  have hsupp : s.support.card ≤ 8 := by simpa using Finset.card_le_univ s.support
  unfold wickSpinLength
  omega

/-- The exact integer gauge is tabulated in units of `1 / 10000000`. -/
def wickEightSixGauge (u : WickEightSpin → ℕ) (s : WickEightSpin) : ℝ :=
  (u s : ℝ) / 10000000

/-- The integer numerator from the manuscript's `torus_fourth_check.py`. -/
def wickEightSixRowNumerator (u : WickEightSpin → ℕ) (i : ℕ) (s : WickEightSpin) : ℕ :=
  ∑ t ∈ wickEightSpinStates, 2 ^ (7 - wickSpinLength t) * u t ^ (4 - i) *
    6 ^ (i * (7 - wickSpinDistance s t))

/-- Denominator after cancelling the two rows' common gauge scale. -/
def wickEightSixRowScale (i : ℕ) : ℕ := 2 ^ 5 * 6 ^ (7 * i) * 10000000 ^ (4 - 2 * i)

private theorem wickEightSixRowTerm_cleared (u : WickEightSpin → ℕ) (i : ℕ) (s : WickEightSpin)
    {t : WickEightSpin} (ht : t ∈ wickEightSpinStates) :
    (2 : ℝ) ^ 5 * 6 ^ (7 * i) * 10000000 ^ (4 - i) *
        (wickEightExtractedWeight t * wickEightSixGauge u t ^ (4 - i) * wickSpinEdgeWeight 6 s t ^ i) =
      ((2 ^ (7 - wickSpinLength t) * u t ^ (4 - i) * 6 ^ (i * (7 - wickSpinDistance s t)) : ℕ) : ℝ) := by
  have ht₀ := wickEightSpinLength_two_le_of_mem ht
  have ht₁ := wickEightSpinLength_le_seven t
  have hs : wickSpinDistance s t ≤ 7 := wickEightSpinLength_le_seven (s⁻¹ * t)
  have htwo : (2 : ℝ) ^ 5 = 2 ^ (wickSpinLength t - 2) * 2 ^ (7 - wickSpinLength t) := by
    rw [← pow_add, show wickSpinLength t - 2 + (7 - wickSpinLength t) = 5 by omega]
  have hsix : (6 : ℝ) ^ (7 * i) = 6 ^ (wickSpinDistance s t * i) * 6 ^ (i * (7 - wickSpinDistance s t)) := by
    rw [← pow_add, Nat.mul_comm (wickSpinDistance s t) i, ← Nat.mul_add,
      show wickSpinDistance s t + (7 - wickSpinDistance s t) = 7 by omega, Nat.mul_comm i 7]
  simp only [htwo, hsix, wickEightExtractedWeight, wickEightSixGauge, wickSpinEdgeWeight, div_pow,
    one_div, inv_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Clearing the positive denominator turns the real row into a natural-number sum. -/
theorem wickEightSixRow_cleared (u : WickEightSpin → ℕ) (i : ℕ) (s : WickEightSpin) :
    (2 : ℝ) ^ 5 * 6 ^ (7 * i) * 10000000 ^ (4 - i) * wickEightGaugeRow 6 (wickEightSixGauge u) i s =
      (wickEightSixRowNumerator u i s : ℝ) := by
  rw [wickEightGaugeRow, Finset.mul_sum, wickEightSixRowNumerator, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t ht ↦ wickEightSixRowTerm_cleared u i s ht

/-- The integer inequality checked by the original certificate implies its
real predecessor row bound at bond dimension six. -/
theorem wickEightSixGaugeRow_le_of_int (u : WickEightSpin → ℕ) {i n m : ℕ} (hi : i ≤ 2) (hm : 0 < m)
    (s : WickEightSpin) (h : m * wickEightSixRowNumerator u i s ≤ n * wickEightSixRowScale i * u s ^ i) :
    wickEightGaugeRow 6 (wickEightSixGauge u) i s ≤ ((n : ℝ) / m) * wickEightSixGauge u s ^ i := by
  let C := (2 : ℝ) ^ 5 * 6 ^ (7 * i) * 10000000 ^ (4 - i)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hC : 0 < (m : ℝ) * C := by dsimp [C]; positivity
  have hscale : C = (wickEightSixRowScale i : ℝ) * 10000000 ^ i := by
    simp only [C, wickEightSixRowScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
      ← pow_add, show 4 - 2 * i + i = 4 - i by omega]
  have hc : C * wickEightGaugeRow 6 (wickEightSixGauge u) i s = (wickEightSixRowNumerator u i s : ℝ) :=
    wickEightSixRow_cleared u i s
  have hCheck : (m : ℝ) * (wickEightSixRowNumerator u i s : ℝ) ≤
      (n : ℝ) * (wickEightSixRowScale i : ℝ) * (u s : ℝ) ^ i := by exact_mod_cast h
  have hbound : wickEightGaugeRow 6 (wickEightSixGauge u) i s * ((m : ℝ) * C) ≤
      ((n : ℝ) / m) * wickEightSixGauge u s ^ i * ((m : ℝ) * C) := calc
    _ = (m : ℝ) * wickEightSixRowNumerator u i s := by
      rw [mul_comm (wickEightGaugeRow 6 (wickEightSixGauge u) i s), mul_assoc, hc]
    _ ≤ (n : ℝ) * wickEightSixRowScale i * (u s : ℝ) ^ i := hCheck
    _ = ((n : ℝ) / m) * wickEightSixGauge u s ^ i * ((m : ℝ) * C) := by
      rw [hscale]
      have he : wickEightSixGauge u s ^ i * (10000000 : ℝ) ^ i = (u s : ℝ) ^ i := by
        rw [wickEightSixGauge, div_pow, div_mul_cancel₀ _ (by positivity)]
      have hn : (n : ℝ) / m * m = n := div_mul_cancel₀ _ hm'.ne'
      have reorder (a b c d e : ℝ) : a * b * (c * (d * e)) = (a * c) * d * (b * e) := by ring
      rw [reorder, hn, he]
  exact le_of_mul_le_mul_right hbound hC

/-- The same certified row bound holds at every greater bond dimension. -/
theorem wickEightGaugeRow_le_of_six {d : ℝ} (hd : 6 ≤ d)
    (u : WickEightSpin → ℕ) {i n m : ℕ} (hi : i ≤ 2) (hm : 0 < m)
    (s : WickEightSpin) (h : m * wickEightSixRowNumerator u i s ≤ n * wickEightSixRowScale i * u s ^ i) :
    wickEightGaugeRow d (wickEightSixGauge u) i s ≤ ((n : ℝ) / m) * wickEightSixGauge u s ^ i :=
  (wickEightGaugeRow_antitone (by norm_num) hd (wickEightSixGauge u)
    (fun _ _ ↦ by unfold wickEightSixGauge; positivity) i s).trans
      (wickEightSixGaugeRow_le_of_int u hi hm s h)

/-- The integer lower-bound column also controls each boundary bond. -/
theorem wickEightSixGauge_boundary_of_int {d : ℝ} (hd : 6 ≤ d)
    (u : WickEightSpin → ℕ) (s : WickEightSpin) (h : 10000000 ≤ u s * 6 ^ (wickSpinLength s - 2)) :
    d⁻¹ ^ (wickSpinLength s - 2) ≤ wickEightSixGauge u s := by
  have h₆ : (0 : ℝ) < 6 := by norm_num
  have h₆' : (0 : ℝ) < 6 ^ (wickSpinLength s - 2) := pow_pos h₆ _
  have h' : (10000000 : ℝ) ≤ (u s : ℝ) * 6 ^ (wickSpinLength s - 2) := by exact_mod_cast h
  calc
    _ ≤ (6 : ℝ)⁻¹ ^ (wickSpinLength s - 2) :=
      pow_le_pow_left₀ (inv_nonneg.mpr (h₆.trans_le hd).le) ((inv_le_inv₀ (h₆.trans_le hd) h₆).mpr hd) _
    _ ≤ _ := by
      unfold wickEightSixGauge
      rw [inv_pow, ← one_div]
      exact (div_le_div_iff₀ h₆' (by norm_num)).mpr (by simpa using h')

end PEPSProofs.ReadoutBorn
