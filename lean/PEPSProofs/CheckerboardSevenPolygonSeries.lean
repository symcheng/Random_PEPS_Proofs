import PEPSProofs.CheckerboardSevenPolygonMass
import PEPSProofs.ReadoutContourCountFiniteDLongSimpleTail
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenSeed

/-! Combine the heading-sensitive closing block with the checked 22-step seed.
No individual polygon counts above perimeter eighteen are required. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem closingSeed_weight :
    OrderSixteenRate.seedWeight (OrderSixteenRate.project OrderSixteenRate.baseData.start) =
      4948489737 := by
  decide +kernel

theorem closingSeed_count {S T : Type*} (A : ContourMemoryAutomaton S)
    (B : ContourMemoryAutomaton T)
    (hc : ∀ h p, (closingCodes B 55 h p).card ≤ closingTailCap)
    (k : ℕ) (hk : 55 + 22 ≤ 2 * k + 3) :
    2 * (2 * k + 4) * elementaryPolygonCount k ≤
      (4 * closingTailCap) * (A.accepted A.start (2 * k + 3 - 55)).card := by
  exact directedPolygonCount_closingCodes A B k 55 _ (by decide) (by omega) fun _ _ _ ↦ hc _ _

theorem polygonSeries_of_closingCodes {T : Type*} (B : ContourMemoryAutomaton T)
    (hs : ∀ i < 29, (closingCodes B (2 * (8 + i) + 3) 0 (-step 0)).card ≤ closingCaps[i]?.getD 0)
    (hc : ∀ h p, (closingCodes B 55 h p).card ≤ closingTailCap) :
    Summable (fun k : ℕ ↦ (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)) ∧
      elementaryPolygonSeries (739 / 2000) ≤ 35118 / 1000000 := by
  obtain ⟨hSumm, hSeries⟩ :=
    OrderSixteenRate.baseData.polygonSeries_prefix_tail_of_directed_seed_check
      OrderSixteenRate.orderSixteen_checkedSeed (m := 55) (cap := closingTailCap)
      (fun hb ↦ closingSeed_count (OrderSixteenRate.baseData.toAutomaton hb) B hc)
      (z := 739 / 2000) (by norm_num) (by norm_num) 37 200 (by decide)
  have hDiv (j : ℕ) : 2 * ((37 + j : ℕ) : ℝ) + 4 = 78 + 2 * (j : ℝ) := by
    push_cast
    ring
  refine ⟨hSumm, hSeries.trans ?_⟩
  simp only [closingSeed_weight, Nat.cast_ofNat, show 2 * 37 + 3 - (55 + 22) = 0 by rfl,
    pow_zero, mul_one, show 2 * 37 + 4 = 78 by rfl, hDiv]
  exact (add_le_add (closingBudget_prefix B hs) closingTailBudget_real).trans (by norm_num)

end PEPSProofs.ReadoutBorn
