import PEPSProofs.ReadoutContourCountFiniteDLongSimpleTail
import PEPSProofs.ReadoutContourCountFiniteDLongEighteenCompletion

/-! The manuscript-radius series comparison using the order-sixteen
22-step seed and the checked eighteen-turn cap. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.ContourMemoryData

private def seededRate : ℚ := 67347 / 25000
private def seededRadius : ℚ := 739 / 2000
private def seededBase : ℚ := (seededRate * seededRadius) ^ 2
private def seededAmplitude : ℚ :=
  2 * 738690 * (1684 / 1000) * seededRate ^ 93 * seededRadius ^ 112
private def seededTail : ℚ :=
  (∑ j ∈ Finset.range 200, seededAmplitude * seededBase ^ j / (112 + 2 * (j : ℚ))) +
    seededAmplitude * seededBase ^ 200 / ((112 + 2 * 200) * (1 - seededBase))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem orderSixteen_prefix_tail_rational :
    (3053 : ℚ) / 100000 + seededTail ≤ 35118 / 1000000 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
/-- The checked rate seed and the stated finite prefix recover the
manuscript polygon-mass bound with its original radius and threshold. -/
theorem polygonSeries_le_of_orderSixteen_seed {n : ℕ} (data : ContourMemoryData n)
    {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ}
    (hTable : data.checkSeed 22 rows weight 67347 25000 = true)
    (hWeight : (weight data.start : ℝ) ≤ (1684 / 1000 : ℝ) * (67347 / 25000 : ℝ) ^ 22)
    (hPrefix : (∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^
      (2 * k + 4)) ≤ 3053 / 100000) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 := by
  let z : ℝ := 739 / 2000
  let rate : ℝ := 67347 / 25000
  let base := (rate * z) ^ 2
  let amp := 2 * 738690 * (weight data.start : ℝ) * rate ^ 71 * z ^ 112
  let ampBound := 2 * 738690 * (1684 / 1000 : ℝ) * rate ^ 93 * z ^ 112
  let prefixSum := ∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)
  have hZ : 0 ≤ z := by norm_num [z]
  have hRate : rate * z < 1 := by norm_num [rate, z]
  have hBase : base < 1 := by norm_num [base, rate, z]
  obtain ⟨hSumm, hSeries⟩ := data.polygonSeries_prefix_tail_of_simple_completion_seed_check hTable
    (by decide : 0 < (18 : ℕ)) eighteenSimpleTurnCompletionCard_le hZ hRate 54 200 (by decide)
  have hAmp : amp ≤ ampBound := by
    dsimp only [amp, ampBound]
    have hW : (weight data.start : ℝ) ≤ (1684 / 1000 : ℝ) * rate ^ 22 := hWeight
    have hz : 0 ≤ (2 * 738690 : ℝ) * rate ^ 71 * z ^ 112 := by positivity
    calc
      _ = ((2 * 738690 : ℝ) * rate ^ 71 * z ^ 112) * (weight data.start : ℝ) := by ring
      _ ≤ ((2 * 738690 : ℝ) * rate ^ 71 * z ^ 112) * ((1684 / 1000 : ℝ) * rate ^ 22) :=
        mul_le_mul_of_nonneg_left hW hz
      _ = _ := by rw [show (93 : ℕ) = 71 + 22 by decide, pow_add]; ring
  have hSeries' : elementaryPolygonSeries z ≤ prefixSum +
      ((∑ j ∈ Finset.range 200, amp * base ^ j / (112 + 2 * (j : ℝ))) +
        amp * base ^ 200 / ((112 + 2 * 200) * (1 - base))) := by
    have hDiv (j : ℕ) : 2 * ((54 + j : ℕ) : ℝ) + 4 = 112 + 2 * (j : ℝ) := by
      push_cast
      ring
    simpa only [prefixSum, amp, base, rate, Nat.cast_ofNat, hDiv] using hSeries
  have hTailBound :
      (∑ j ∈ Finset.range 200, amp * base ^ j / (112 + 2 * (j : ℝ))) +
        amp * base ^ 200 / ((112 + 2 * 200) * (1 - base)) ≤
      (∑ j ∈ Finset.range 200, ampBound * base ^ j / (112 + 2 * (j : ℝ))) +
        ampBound * base ^ 200 / ((112 + 2 * 200) * (1 - base)) := by
    apply add_le_add
    · exact Finset.sum_le_sum fun j _ ↦
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAmp (by positivity)) (by positivity)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAmp (by positivity))
        (by positivity [sub_nonneg.mpr hBase.le])
  have hRational : (3053 : ℝ) / 100000 +
      ((∑ j ∈ Finset.range 200, ampBound * base ^ j / (112 + 2 * (j : ℝ))) +
        ampBound * base ^ 200 / ((112 + 2 * 200) * (1 - base))) ≤ 35118 / 1000000 := by
    have hRat := orderSixteen_prefix_tail_rational
    unfold seededTail seededAmplitude seededBase seededRate seededRadius at hRat
    dsimp only [ampBound, base, rate, z]
    have hReal := (Rat.cast_le (K := ℝ)).mpr hRat
    push_cast at hReal
    exact hReal
  exact ⟨hSumm, hSeries'.trans ((add_le_add hPrefix hTailBound).trans hRational)⟩

end PEPSProofs.ReadoutBorn.ContourMemoryData
