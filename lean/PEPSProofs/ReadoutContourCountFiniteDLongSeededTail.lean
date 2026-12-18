import PEPSProofs.ReadoutContourCountFiniteDLongSeeded

/-! Weighted tails after a checked seed. A finite part of the remainder
may retain its changing perimeter divisor before a geometric bound. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn.ContourMemoryData

variable {n : ℕ} (data : ContourMemoryData n)

/-- A checked finite state table and a finite coefficient prefix give a
series bound. The first (J) terms of the remainder retain their own
perimeter factors, which sharpens the estimate near the radius limit. -/
theorem polygonSeries_prefix_tail_rooted_of_seed_check {seed : ℕ} {rows : ℕ → Fin n → ℕ}
    {weight : Fin n → ℕ} {numerator denominator : ℕ}
    (h : data.checkSeed seed rows weight numerator denominator = true)
    {z : ℝ} (hz : 0 ≤ z)
    (hSubcritical : ((numerator : ℝ) / denominator) * z < 1)
    (K J : ℕ) (hK : seed ≤ 2 * K + 1) :
    let rate := (numerator : ℝ) / denominator
    let base := (rate * z) ^ 2
    let amp := (2 * 234) * (weight data.start : ℝ) * rate ^ (2 * K + 1 - seed) * z ^ (2 * K + 10)
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) ∧
      elementaryPolygonSeries z ≤
        (∑ k ∈ Finset.range (K + 3), (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) +
        ((∑ j ∈ Finset.range J, amp * base ^ j / (2 * ((K + j : ℕ) : ℝ) + 10)) +
          amp * base ^ J / ((2 * ((K + J : ℕ) : ℝ) + 10) * (1 - base))) := by
  let rate := (numerator : ℝ) / denominator
  let base := (rate * z) ^ 2
  let amp := (2 * 234) * (weight data.start : ℝ) * rate ^ (2 * K + 1 - seed) * z ^ (2 * K + 10)
  let a (k : ℕ) := (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)
  let b (j : ℕ) := amp * base ^ j / (2 * ((K + j : ℕ) : ℝ) + 10)
  have hRate : 0 ≤ rate := by positivity
  have hBase₀ : 0 ≤ base := sq_nonneg _
  have hBase : base < 1 := by
    dsimp only [base]
    simpa only [one_pow] using pow_lt_pow_left₀ hSubcritical (mul_nonneg hRate hz) (show 2 ≠ 0 by decide)
  have hGeom := summable_geometric_of_lt_one hBase₀ hBase
  have hCoeff (j : ℕ) : a (j + (K + 3)) ≤ b j := by
    rw [show j + (K + 3) = (K + j) + 3 by omega]
    have hSeed : seed ≤ 2 * (K + j) + 1 := by omega
    calc
      _ ≤ ((2 * 234) * (weight data.start : ℝ) * rate ^ (2 * (K + j) + 1 - seed) /
          (2 * ((K + j : ℕ) : ℝ) + 10)) * z ^ (2 * (K + j + 3) + 4) :=
        mul_le_mul_of_nonneg_right (data.rooted_coefficient_le_of_seed_check h (K + j) hSeed)
          (pow_nonneg hz _)
      _ = _ := by
        dsimp only [b, amp, base]
        rw [show 2 * (K + j) + 1 - seed = (2 * K + 1 - seed) + 2 * j by omega,
          show 2 * (K + j + 3) + 4 = (2 * K + 10) + 2 * j by omega,
          pow_add rate, pow_add z, pow_mul rate, pow_mul z, mul_pow, mul_pow, div_mul_eq_mul_div]
        ring
  have hB₀ (j : ℕ) : 0 ≤ b j := by dsimp only [b]; positivity
  have hB (j : ℕ) : b (j + J) ≤ (amp * base ^ J / (2 * ((K + J : ℕ) : ℝ) + 10)) * base ^ j := by
    dsimp only [b]
    rw [div_mul_eq_mul_div, show amp * base ^ (j + J) =
      amp * base ^ J * base ^ j by rw [pow_add]; ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hBSum : Summable b :=
    (summable_nat_add_iff J).mp (Summable.of_nonneg_of_le (fun j ↦ hB₀ (j + J)) hB (hGeom.mul_left _))
  have hASum : Summable a :=
    (summable_nat_add_iff (K + 3)).mp
      (Summable.of_nonneg_of_le (fun j ↦ by dsimp only [a]; positivity) hCoeff hBSum)
  have hMainTail := ((summable_nat_add_iff (K + 3)).mpr hASum).tsum_le_tsum hCoeff hBSum
  have hRest := ((summable_nat_add_iff J).mpr hBSum).tsum_le_tsum hB (hGeom.mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hBase₀ hBase, ← div_eq_mul_inv, div_div] at hRest
  refine ⟨hASum, ?_⟩
  change (∑' k, a k) ≤ (∑ k ∈ Finset.range (K + 3), a k) + ((∑ j ∈ Finset.range J, b j) + _)
  rw [← hASum.sum_add_tsum_nat_add (K + 3)]
  apply add_le_add_right
  apply hMainTail.trans
  rw [← hBSum.sum_add_tsum_nat_add J]
  exact add_le_add_right hRest _

end PEPSProofs.ReadoutBorn.ContourMemoryData
