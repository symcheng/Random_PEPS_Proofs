import PEPSProofs.ReadoutContourCountFiniteDLongPrefixPerimeterEighteen
import PEPSProofs.ReadoutContourCountFiniteDLongOrderSixteenCandidate

/-! Reuse the checked eight-term polygon prefix and the seeded closure bound
at lengths 108 and 110. The remaining table supplies upper targets, not an
enumeration proof. Entries come from seam_polygon_counts.tsv, lengths 20 to 106. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

set_option maxRecDepth 4096

def weightedPolygon (k : ℕ) :=
  (elementaryPolygonCount k : ℝ) * (739 / 2000 : ℝ) ^ (2 * k + 4)

def closureBudget (k : ℕ) : ℚ :=
  2 * 738690 * (1684 / 1000 * (67347 / 25000) ^ 22) *
    ((67347 / 25000) ^ (2 * k + 3 - 40)) / (2 * k + 4) *
    (739 / 2000) ^ (2 * k + 4)

theorem closure_bound (k : ℕ) (hk : 19 ≤ k) :
    weightedPolygon k ≤ (closureBudget k : ℝ) := by
  have hc := OrderSixteenRate.baseData.rooted_coefficient_le_of_simple_completion_seed_check
    OrderSixteenRate.orderSixteen_checkedSeed (by decide : 0 < (18 : ℕ))
    eighteenSimpleTurnCompletionCard_le k (by omega)
  have hw := OrderSixteenRate.seedWeight_start_le
  unfold weightedPolygon closureBudget
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine hc.trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)) (by positivity)

theorem final_two :
    (∑ k ∈ Finset.range 2, weightedPolygon (52 + k)) ≤ 184 / 1000000 := by
  have h : closureBudget 52 + closureBudget 53 ≤ (184 / 1000000 : ℚ) := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  exact (add_le_add (closure_bound 52 (by decide)) (closure_bound 53 (by decide))).trans hr

def middleTable : Array ℕ := #[
  81826, 449572, 2521270, 14385376, 83290424, 488384528, 2895432660, 17332874364, 104653427012,
  636737003384, 3900770002646, 24045500114388, 149059814328236, 928782423033008, 5814401613289290,
  36556766640745936, 230757492737449636, 1461972662850874916, 9293993428791901042,
  59270905595010696944, 379108737793289505364, 2431560774079622817356, 15636142410456687798584,
  100792521026456246096640, 651206027727607425003232, 4216407618470423070733556,
  27355731801639756123505014, 177822806050324126648352460, 1158018792676190545425711414,
  7554259214694896127239818088, 49360379260931646965916677280, 323028185951187646733521902740,
  2117118644744425875029583096670, 13895130612692826326409919713700,
  91319729650588816198004801698400, 600931442757555468862970353941700,
  3959306049439766117380237943449096, 26117050944268596220897591868398452,
  172472018113289556124895798382016316, 1140203722938033441542255979068861816,
  7545649677448506970646886033356862162, 49985425311177130573540712929060556804,
  331440783010043009106782321492277936522, 2199725502650970871182263620080571090156]

theorem middle_size : middleTable.size = 44 := by
  rfl

/-- Each entry allows an extra two percent, so upper bounds on counts suffice. -/
def middleCap (k : ℕ) : ℕ := 51 * middleTable[k]?.getD 0 / 50

def middleTerm (k : ℕ) : ℚ :=
  (middleCap k : ℚ) * (739 / 2000 : ℚ) ^ (2 * (8 + k) + 4)

theorem middle_budget :
    ((List.range 44).map middleTerm).sum ≤ (925 / 1000000 : ℚ) := by
  decide +kernel

theorem middle_real :
    (∑ k ∈ Finset.range 44,
      (middleCap k : ℝ) * (739 / 2000 : ℝ) ^ (2 * (8 + k) + 4)) ≤ 925 / 1000000 := by
  have h := (Rat.cast_le (K := ℝ)).mpr middle_budget
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Rat.cast_sum] at h
  unfold middleTerm at h
  push_cast at h
  exact h

def PolygonCounts : Prop :=
  ∀ k < 44, elementaryPolygonCount (8 + k) ≤ middleCap k

theorem middle_bound (hp : PolygonCounts) :
    (∑ k ∈ Finset.range 44, weightedPolygon (8 + k)) ≤ 925 / 1000000 := by
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) middle_real
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp k (Finset.mem_range.mp hk)))
    (by positivity)

theorem prefix_of_counts (hp : PolygonCounts) :
    (∑ k ∈ Finset.range 54, (elementaryPolygonCount k : ℝ) *
      (739 / 2000 : ℝ) ^ (2 * k + 4)) ≤ 3053 / 100000 := by
  apply manuscript_readoutPrefix_le_of_after_eighteen
  change (∑ k ∈ Finset.range 46, weightedPolygon (8 + k)) ≤ _
  rw [show 46 = 44 + 2 by rfl, Finset.sum_range_add]
  simp only [← Nat.add_assoc, show 8 + 44 = 52 by rfl]
  linarith only [middle_bound hp, final_two]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
