import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenSeed
import PEPSProofs.ReadoutContourCountFiniteDLongSimpleTail
import PEPSProofs.ReadoutContourCountFiniteDLongEighteenCompletion

/-! The exact seed weight and a longer checked part of the tail reduce the
sufficient finite prefix from perimeter 110 to perimeter 104. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private def rate : ℚ := 67347 / 25000
private def radius : ℚ := 739 / 2000
private def base : ℚ := (rate * radius) ^ 2
private def amplitude : ℚ := 2 * 738690 * 4948489737 * rate ^ 65 * radius ^ 106

private def tailBlock (length offset : ℕ) : ℚ :=
  ∑ j ∈ Finset.range length, amplitude * base ^ (offset + j) / (106 + 2 * ((offset + j : ℕ) : ℚ))

private theorem tailBlock_add (m n offset : ℕ) :
    tailBlock (m + n) offset = tailBlock m offset + tailBlock n (offset + m) := by
  simp only [tailBlock, Finset.sum_range_add, Nat.add_assoc]

private def tailAfterBlocks : ℚ := amplitude * base ^ 400 / ((106 + 2 * 400) * (1 - base))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem shortPrefix_tail_rational :
    (3033 : ℚ) / 100000 + (tailBlock 400 0 + tailAfterBlocks) ≤ 35118 / 1000000 := by
  have h₀ : tailBlock 50 0 ≤ 27966535 / 10000000000 := by decide +kernel
  have h₁ : tailBlock 50 50 ≤ 10354526 / 10000000000 := by decide +kernel
  have h₂ : tailBlock 50 100 ≤ 4635208 / 10000000000 := by decide +kernel
  have h₃ : tailBlock 50 150 ≤ 2266593 / 10000000000 := by decide +kernel
  have h₄ : tailBlock 50 200 ≤ 1167129 / 10000000000 := by decide +kernel
  have h₅ : tailBlock 50 250 ≤ 621793 / 10000000000 := by decide +kernel
  have h₆ : tailBlock 50 300 ≤ 339361 / 10000000000 := by decide +kernel
  have h₇ : tailBlock 50 350 ≤ 188588 / 10000000000 := by decide +kernel
  have hRest : tailAfterBlocks ≤ 301197 / 10000000000 := by decide +kernel
  rw [show tailBlock 400 0 = tailBlock (350 + 50) 0 from rfl, tailBlock_add 350 50,
    show tailBlock 350 0 = tailBlock (300 + 50) 0 from rfl, tailBlock_add 300 50,
    show tailBlock 300 0 = tailBlock (250 + 50) 0 from rfl, tailBlock_add 250 50,
    show tailBlock 250 0 = tailBlock (200 + 50) 0 from rfl, tailBlock_add 200 50,
    show tailBlock 200 0 = tailBlock (150 + 50) 0 from rfl, tailBlock_add 150 50,
    show tailBlock 150 0 = tailBlock (100 + 50) 0 from rfl, tailBlock_add 100 50,
    show tailBlock 100 0 = tailBlock (50 + 50) 0 from rfl, tailBlock_add 50 50]
  change (3033 : ℚ) / 100000 + (_ + tailAfterBlocks) ≤ 35118 / 1000000
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hRest]

/-- A weighted finite-prefix bound through perimeter 104 suffices for the
manuscript threshold at its original radius. -/
theorem polygonSeries_le_of_orderSixteen_prefix_through_104
    (hPrefix : (∑ k ∈ Finset.range 51, (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^
      (2 * k + 4)) ≤ 3033 / 100000) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 := by
  let z : ℝ := 739 / 2000
  let r : ℝ := 67347 / 25000
  let b := (r * z) ^ 2
  let a := 2 * 738690 * 4948489737 * r ^ 65 * z ^ 106
  have hz : 0 ≤ z := by norm_num [z]
  have hr : r * z < 1 := by norm_num [r, z]
  obtain ⟨hSummable, hSeries⟩ := OrderSixteenRate.baseData.polygonSeries_prefix_tail_of_simple_completion_seed_check
    OrderSixteenRate.orderSixteen_checkedSeed (by decide : 0 < (18 : ℕ))
    eighteenSimpleTurnCompletionCard_le hz hr 51 400 (by decide)
  have hWeight : OrderSixteenRate.seedWeight (OrderSixteenRate.project OrderSixteenRate.baseData.start) =
      4948489737 := by decide +kernel
  have hDen (j : ℕ) : 2 * ((51 + j : ℕ) : ℝ) + 4 = 106 + 2 * (j : ℝ) := by
    push_cast
    ring
  have hSeries' : elementaryPolygonSeries z ≤
      (∑ k ∈ Finset.range 51, (elementaryPolygonCount k : ℝ) * z ^ (2 * k + 4)) +
        ((∑ j ∈ Finset.range 400, a * b ^ j / (106 + 2 * (j : ℝ))) +
          a * b ^ 400 / ((106 + 2 * 400) * (1 - b))) := by
    simpa only [a, b, r, hWeight, hDen, Nat.cast_ofNat] using hSeries
  have hChecked := (Rat.cast_le (K := ℝ)).mpr shortPrefix_tail_rational
  unfold tailBlock tailAfterBlocks amplitude base rate radius at hChecked
  simp only [Nat.zero_add] at hChecked
  push_cast at hChecked
  exact ⟨hSummable, hSeries'.trans ((add_le_add hPrefix le_rfl).trans hChecked)⟩

end PEPSProofs.ReadoutBorn
