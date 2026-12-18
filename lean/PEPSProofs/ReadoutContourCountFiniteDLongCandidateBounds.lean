import PEPSProofs.ReadoutContourCountFiniteDLongSimpleTail

/-! Sufficient certificate parameters at the manuscript radius. The
terminal inequality is checked exactly in rationals. The finite
coefficient prefix, transition data and long closing cap are inputs. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.ContourMemoryData

private def candidateRate : ℚ := 269385 / 100000
private def candidateRadius : ℚ := 739 / 2000
private def candidateBase : ℚ := (candidateRate * candidateRadius) ^ 2
private def candidateAmplitude : ℚ :=
  2 * 756258 * (1684 / 1000) * candidateRate ^ 93 * candidateRadius ^ 112
private def candidateTail : ℚ :=
  (∑ j ∈ Finset.range 200, candidateAmplitude * candidateBase ^ j / (112 + 2 * (j : ℚ))) +
    candidateAmplitude * candidateBase ^ 200 / ((112 + 2 * 200) * (1 - candidateBase))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem candidate_prefix_tail_rational :
    (3032 : ℚ) / 100000 + candidateTail ≤ 35118 / 1000000 := by
  decide +kernel

/-- The stated finite data are sufficient to recover the manuscript's
polygon-mass bound with its original radius and threshold. -/
theorem polygonSeries_le_of_candidate_certificate {n : ℕ} (data : ContourMemoryData n)
    {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ}
    (hTable : data.checkSeed 40 rows weight 269385 100000 = true)
    (hWeight : (weight data.start : ℝ) ≤ (1684 / 1000 : ℝ) * (269385 / 100000 : ℝ) ^ 40)
    (hClose : ∀ heading target, (simpleTurnCompletions 18 heading target).card ≤ 756258)
    (hPrefix : (∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^
      (2 * k + 4)) ≤ 3032 / 100000) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 := by
  let z : ℝ := 739 / 2000
  let rate : ℝ := 269385 / 100000
  let base := (rate * z) ^ 2
  let amp := 2 * 756258 * (weight data.start : ℝ) * rate ^ 53 * z ^ 112
  let ampBound := 2 * 756258 * (1684 / 1000 : ℝ) * rate ^ 93 * z ^ 112
  let prefixSum := ∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)
  have hZ : 0 ≤ z := by norm_num [z]
  have hRate : rate * z < 1 := by norm_num [rate, z]
  have hBase : base < 1 := by norm_num [base, rate, z]
  obtain ⟨hSumm, hSeries⟩ := data.polygonSeries_prefix_tail_of_simple_completion_seed_check hTable
    (by decide : 0 < (18 : ℕ)) hClose hZ hRate 54 200 (by decide)
  have hAmp : amp ≤ ampBound := by
    dsimp only [amp, ampBound]
    have hW : (weight data.start : ℝ) ≤ (1684 / 1000 : ℝ) * rate ^ 40 := hWeight
    have hz : 0 ≤ (2 * 756258 : ℝ) * rate ^ 53 * z ^ 112 := by positivity
    calc
      _ = ((2 * 756258 : ℝ) * rate ^ 53 * z ^ 112) * (weight data.start : ℝ) := by ring
      _ ≤ ((2 * 756258 : ℝ) * rate ^ 53 * z ^ 112) * ((1684 / 1000 : ℝ) * rate ^ 40) :=
        mul_le_mul_of_nonneg_left hW hz
      _ = _ := by rw [show (93 : ℕ) = 53 + 40 by decide, pow_add]; ring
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
  have hRational : (3032 : ℝ) / 100000 +
      ((∑ j ∈ Finset.range 200, ampBound * base ^ j / (112 + 2 * (j : ℝ))) +
        ampBound * base ^ 200 / ((112 + 2 * 200) * (1 - base))) ≤ 35118 / 1000000 := by
    have hRat := candidate_prefix_tail_rational
    unfold candidateTail candidateAmplitude candidateBase candidateRate candidateRadius at hRat
    dsimp only [ampBound, base, rate, z]
    have hReal := (Rat.cast_le (K := ℝ)).mpr hRat
    push_cast at hReal
    exact hReal
  exact ⟨hSumm, hSeries'.trans ((add_le_add hPrefix hTailBound).trans hRational)⟩

end PEPSProofs.ReadoutBorn.ContourMemoryData
