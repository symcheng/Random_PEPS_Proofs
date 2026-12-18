import PEPSProofs.ReadoutContourCountFiniteDLongSeeded
import PEPSProofs.ReadoutContourCountFiniteDLongSimpleClosure

/-! Combine a checked transition-count seed and any certified simple
closing-block cap to bound the weighted contour series. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.ContourMemoryData

variable {n : ℕ} (data : ContourMemoryData n)

/-- A directed polygon bound can depend on both the initial and terminal headings. -/
theorem rooted_coefficient_le_of_directed_seed_check
    {seed : ℕ} {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ} {numerator denominator : ℕ}
    (h : data.checkSeed seed rows weight numerator denominator = true)
    {m cap : ℕ}
    (hCap : ∀ (hb : data.check = true) (k : ℕ), m + seed ≤ 2 * k + 3 →
      2 * (2 * k + 4) * elementaryPolygonCount k ≤
        (4 * cap) * ((data.toAutomaton hb).accepted data.start (2 * k + 3 - m)).card)
    (k : ℕ) (hk : m + seed ≤ 2 * k + 3) :
    (elementaryPolygonCount k : ℝ) ≤
      2 * (cap : ℝ) * (weight data.start : ℝ) *
        (((numerator : ℝ) / denominator) ^ (2 * k + 3 - (m + seed))) / (2 * (k : ℝ) + 4) := by
  have hChecked : data.check = true ∧ checkContourCountPrefix data.next seed rows = true ∧
      0 < denominator ∧ ∀ s, rows seed s ≤ weight s ∧
        denominator * (∑ a : Fin 3, (data.next s a).elim 0 weight) ≤ numerator * weight s := by
    simpa [checkSeed, List.all_eq_true, and_assoc] using h
  obtain ⟨hBase, hTable, hDen, hRows⟩ := hChecked
  let A := data.toAutomaton hBase
  let rate := (numerator : ℝ) / denominator
  have hDenR : (0 : ℝ) < denominator := by exact_mod_cast hDen
  have hSeed (s : Fin n) : (contourAcceptCount A.next seed s : ℝ) ≤ (weight s : ℝ) := by
    change (contourAcceptCount data.next seed s : ℝ) ≤ (weight s : ℝ)
    rw [contourAcceptCount_eq_of_prefix_check hTable le_rfl]
    exact_mod_cast (hRows s).1
  have hRow (s : Fin n) :
      (∑ a : Fin 3, (A.next s a).elim (0 : ℝ) (fun t ↦ (weight t : ℝ))) ≤ rate * (weight s : ℝ) := by
    have hCast (a : Fin 3) : (A.next s a).elim (0 : ℝ) (fun t ↦ (weight t : ℝ)) =
        (↑((data.next s a).elim (0 : ℕ) weight) : ℝ) := by
      change (data.next s a).elim (0 : ℝ) _ = _
      cases data.next s a <;> simp
    simp only [hCast, ← Nat.cast_sum, rate]
    rw [div_mul_eq_mul_div, le_div_iff₀ hDenR, mul_comm _ (denominator : ℝ)]
    exact_mod_cast (hRows s).2
  have hCard : 2 * (2 * (k : ℝ) + 4) * (elementaryPolygonCount k : ℝ) ≤
      (4 * (cap : ℝ)) * (A.accepted A.start (2 * k + 3 - m)).card := by
    exact_mod_cast hCap hBase k hk
  have hCount := A.accepted_card_le_from_seed seed (fun s ↦ (weight s : ℝ))
    (div_nonneg (Nat.cast_nonneg _) hDenR.le) hSeed hRow (2 * k + 3 - (m + seed)) A.start
  rw [show seed + (2 * k + 3 - (m + seed)) = 2 * k + 3 - m by omega] at hCount
  have hScaled := mul_le_mul_of_nonneg_left hCount (show 0 ≤ (4 : ℝ) * cap by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  change (elementaryPolygonCount k : ℝ) * (2 * (k : ℝ) + 4) ≤
    2 * (cap : ℝ) * (weight A.start : ℝ) * rate ^ (2 * k + 3 - (m + seed))
  linarith only [hCard.trans hScaled]

/-- The verified rooted coefficient using any positive closing-block
length and any checked finite rate seed. -/
theorem rooted_coefficient_le_of_simple_completion_seed_check
    {seed : ℕ} {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ} {numerator denominator : ℕ}
    (h : data.checkSeed seed rows weight numerator denominator = true)
    {m cap : ℕ} (hm : 0 < m)
    (hCap : ∀ heading target, (simpleTurnCompletions m heading target).card ≤ cap)
    (k : ℕ) (hk : m + seed ≤ 2 * k + 3) :
    (elementaryPolygonCount k : ℝ) ≤
      2 * (cap : ℝ) * (weight data.start : ℝ) *
        (((numerator : ℝ) / denominator) ^ (2 * k + 3 - (m + seed))) / (2 * (k : ℝ) + 4) := by
  exact data.rooted_coefficient_le_of_directed_seed_check h (m := m) (cap := cap) (fun hb i hSize ↦
    (data.toAutomaton hb).directedPolygonCount_le_accepted_card_with_simple_completion
      i m cap hm (by omega) hCap) k hk

/-- Sum a finite prefix and a seeded directed tail with the perimeter divisors retained. -/
theorem polygonSeries_prefix_tail_of_directed_seed_check
    {seed : ℕ} {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ} {numerator denominator : ℕ}
    (h : data.checkSeed seed rows weight numerator denominator = true)
    {m cap : ℕ}
    (hCap : ∀ (hb : data.check = true) (k : ℕ), m + seed ≤ 2 * k + 3 →
      2 * (2 * k + 4) * elementaryPolygonCount k ≤
        (4 * cap) * ((data.toAutomaton hb).accepted data.start (2 * k + 3 - m)).card)
    {z : ℝ} (hz : 0 ≤ z)
    (hSubcritical : ((numerator : ℝ) / denominator) * z < 1)
    (K J : ℕ) (hK : m + seed ≤ 2 * K + 3) :
    let rate := (numerator : ℝ) / denominator
    let base := (rate * z) ^ 2
    let amp := 2 * (cap : ℝ) * (weight data.start : ℝ) * rate ^ (2 * K + 3 - (m + seed)) * z ^ (2 * K + 4)
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) ∧
      elementaryPolygonSeries z ≤
        (∑ k ∈ Finset.range K, (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) +
        ((∑ j ∈ Finset.range J, amp * base ^ j / (2 * ((K + j : ℕ) : ℝ) + 4)) +
          amp * base ^ J / ((2 * ((K + J : ℕ) : ℝ) + 4) * (1 - base))) := by
  let rate := (numerator : ℝ) / denominator
  let base := (rate * z) ^ 2
  let amp := 2 * (cap : ℝ) * (weight data.start : ℝ) * rate ^ (2 * K + 3 - (m + seed)) * z ^ (2 * K + 4)
  let a (k : ℕ) := (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)
  let b (j : ℕ) := amp * base ^ j / (2 * ((K + j : ℕ) : ℝ) + 4)
  have hRate : 0 ≤ rate := by positivity
  have hBase₀ : 0 ≤ base := sq_nonneg _
  have hBase : base < 1 := by
    dsimp only [base]
    simpa only [one_pow] using pow_lt_pow_left₀ hSubcritical (mul_nonneg hRate hz) (show 2 ≠ 0 by decide)
  have hGeom := summable_geometric_of_lt_one hBase₀ hBase
  have hCoeff (j : ℕ) : a (j + K) ≤ b j := by
    rw [Nat.add_comm j K]
    have hSeed : m + seed ≤ 2 * (K + j) + 3 := by omega
    calc
      _ ≤ (2 * (cap : ℝ) * (weight data.start : ℝ) * rate ^ (2 * (K + j) + 3 - (m + seed)) /
          (2 * ((K + j : ℕ) : ℝ) + 4)) * z ^ (2 * (K + j) + 4) :=
        mul_le_mul_of_nonneg_right (data.rooted_coefficient_le_of_directed_seed_check
          h hCap (K + j) hSeed) (pow_nonneg hz _)
      _ = _ := by
        dsimp only [b, amp, base]
        rw [show 2 * (K + j) + 3 - (m + seed) = (2 * K + 3 - (m + seed)) + 2 * j by omega,
          show 2 * (K + j) + 4 = (2 * K + 4) + 2 * j by omega,
          pow_add rate, pow_add z, pow_mul rate, pow_mul z, mul_pow, mul_pow, div_mul_eq_mul_div]
        ring
  have hB₀ (j : ℕ) : 0 ≤ b j := by dsimp only [b]; positivity
  have hB (j : ℕ) : b (j + J) ≤ (amp * base ^ J / (2 * ((K + J : ℕ) : ℝ) + 4)) * base ^ j := by
    dsimp only [b]
    rw [div_mul_eq_mul_div, show amp * base ^ (j + J) =
      amp * base ^ J * base ^ j by rw [pow_add]; ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hBSum : Summable b :=
    (summable_nat_add_iff J).mp (Summable.of_nonneg_of_le (fun j ↦ hB₀ (j + J)) hB (hGeom.mul_left _))
  have hASum : Summable a :=
    (summable_nat_add_iff K).mp
      (Summable.of_nonneg_of_le (fun j ↦ by dsimp only [a]; positivity) hCoeff hBSum)
  have hMainTail := ((summable_nat_add_iff K).mpr hASum).tsum_le_tsum hCoeff hBSum
  have hRest := ((summable_nat_add_iff J).mpr hBSum).tsum_le_tsum hB (hGeom.mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hBase₀ hBase, ← div_eq_mul_inv, div_div] at hRest
  refine ⟨hASum, ?_⟩
  change (∑' k, a k) ≤ (∑ k ∈ Finset.range K, a k) + ((∑ j ∈ Finset.range J, b j) + _)
  rw [← hASum.sum_add_tsum_nat_add K]
  apply add_le_add_right
  apply hMainTail.trans
  rw [← hBSum.sum_add_tsum_nat_add J]
  exact add_le_add_right hRest _

/-- Keep the perimeter divisors of the first (J) terms of the
remainder, then bound the rest by a single geometric series. -/
theorem polygonSeries_prefix_tail_of_simple_completion_seed_check
    {seed : ℕ} {rows : ℕ → Fin n → ℕ} {weight : Fin n → ℕ} {numerator denominator : ℕ}
    (h : data.checkSeed seed rows weight numerator denominator = true)
    {m cap : ℕ} (hm : 0 < m)
    (hCap : ∀ heading target, (simpleTurnCompletions m heading target).card ≤ cap)
    {z : ℝ} (hz : 0 ≤ z)
    (hSubcritical : ((numerator : ℝ) / denominator) * z < 1)
    (K J : ℕ) (hK : m + seed ≤ 2 * K + 3) :
    let rate := (numerator : ℝ) / denominator
    let base := (rate * z) ^ 2
    let amp := 2 * (cap : ℝ) * (weight data.start : ℝ) * rate ^ (2 * K + 3 - (m + seed)) * z ^ (2 * K + 4)
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) ∧
      elementaryPolygonSeries z ≤
        (∑ k ∈ Finset.range K, (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) +
        ((∑ j ∈ Finset.range J, amp * base ^ j / (2 * ((K + j : ℕ) : ℝ) + 4)) +
          amp * base ^ J / ((2 * ((K + J : ℕ) : ℝ) + 4) * (1 - base))) := by
  exact data.polygonSeries_prefix_tail_of_directed_seed_check h (m := m) (cap := cap) (fun hb k hSize ↦
    (data.toAutomaton hb).directedPolygonCount_le_accepted_card_with_simple_completion
      k m cap hm (by omega) hCap) hz hSubcritical K J hK

end PEPSProofs.ReadoutBorn.ContourMemoryData
