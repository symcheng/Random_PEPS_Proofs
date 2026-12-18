import PEPSProofs.CheckerboardSevenPolygonTurn
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixPerimeterEighteen

/-! Exact arithmetic budgets for the directional endpoint certificate at z = 739/2000. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn

def closingCaps : List ℕ :=
  [1359448, 9357464, 64700006, 448145252, 3117459764, 21770143818, 152560103542,
   1072359699988, 7558525243878, 53408508085678, 378239439927328, 2684259927289994,
   19085861668205106, 135945063914476010, 969887785734096496, 6930008026363382340,
   49585349074139964496, 355253468154399337682, 2548300710538713910172,
   18300212684261960740266, 131559924750246860570376, 946727138758252185751140,
   6819208459092872879345024, 49161762249721238220751226, 354718325061813881883952458,
   2561430901798500425952224362, 18509990865946553489465679326,
   133855870324939445824526802790, 968636185999909510524713546534]

def closingBudget (i : ℕ) : ℚ :=
  2 * (closingCaps[i]?.getD 0 : ℚ) / (2 * (8 + i) + 4) * (739 / 2000 : ℚ) ^ (2 * (8 + i) + 4)

theorem closingBudget_sum :
    ((List.range 29).map closingBudget).sum ≤ (2890 / 1000000 : ℚ) := by
  decide +kernel

theorem closingBudget_real :
    (∑ i ∈ Finset.range 29, (closingBudget i : ℝ)) ≤ 2890 / 1000000 := by
  have h := (Rat.cast_le (K := ℝ)).mpr closingBudget_sum
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Rat.cast_sum] at h
  push_cast at h
  exact h

theorem closingBudget_term {T : Type*} (B : ContourMemoryAutomaton T) (i : ℕ)
    (hc : (closingCodes B (2 * (8 + i) + 3) 0 (-step 0)).card ≤ closingCaps[i]?.getD 0) :
    (elementaryPolygonCount (8 + i) : ℝ) * (739 / 2000 : ℝ) ^ (2 * (8 + i) + 4) ≤
      (closingBudget i : ℝ) := by
  have ht := polygonCount_closingCodes B (8 + i) _ hc
  unfold closingBudget
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast ht

theorem closingBudget_prefix {T : Type*} (B : ContourMemoryAutomaton T)
    (hc : ∀ i < 29, (closingCodes B (2 * (8 + i) + 3) 0 (-step 0)).card ≤ closingCaps[i]?.getD 0) :
    (∑ k ∈ Finset.range 37, (elementaryPolygonCount k : ℝ) *
      (739 / 2000 : ℝ) ^ (2 * k + 4)) ≤ 32311 / 1000000 := by
  rw [show 37 = 8 + 29 by rfl, Finset.sum_range_add]
  have hFirst : (∑ k ∈ Finset.range 8, (elementaryPolygonCount k : ℝ) *
      (739 / 2000 : ℝ) ^ (2 * k + 4)) ≤ 29421 / 1000000 := by
    rw [polygonPrefix_through_eighteen]
    norm_num
  have hSecond := (Finset.sum_le_sum (s := Finset.range 29) fun i hi ↦
    closingBudget_term B i (hc i (Finset.mem_range.mp hi))).trans closingBudget_real
  exact (add_le_add hFirst hSecond).trans (by norm_num)

def closingTailCap : ℕ := 2602471044928975836134

def closingTailBase : ℚ := (67347 / 25000 * (739 / 2000 : ℚ)) ^ 2

def closingTailAmp : ℚ := 2 * closingTailCap * 4948489737 * (739 / 2000 : ℚ) ^ 78

def closingTailBudget : ℚ :=
  ((List.range 200).map fun j : ℕ ↦ closingTailAmp * closingTailBase ^ j / (78 + 2 * (j : ℚ))).sum +
    closingTailAmp * closingTailBase ^ 200 / ((78 + 2 * 200) * (1 - closingTailBase))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem closingTailBudget_bound : closingTailBudget ≤ 2761 / 1000000 := by
  decide +kernel

theorem closingTailBudget_real :
    let base := ((67347 / 25000 : ℝ) * (739 / 2000 : ℝ)) ^ 2
    let amp := 2 * (closingTailCap : ℝ) * 4948489737 * (739 / 2000 : ℝ) ^ 78
    (∑ j ∈ Finset.range 200, amp * base ^ j / (78 + 2 * (j : ℝ))) +
      amp * base ^ 200 / ((78 + 2 * 200) * (1 - base)) ≤ 2761 / 1000000 := by
  have h := (Rat.cast_le (K := ℝ)).mpr closingTailBudget_bound
  unfold closingTailBudget closingTailBase closingTailAmp at h
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at h
  push_cast at h
  exact h

end PEPSProofs.ReadoutBorn
