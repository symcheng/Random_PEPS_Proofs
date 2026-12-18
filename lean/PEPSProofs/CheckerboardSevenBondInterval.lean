import Mathlib.Data.Int.Log
import PEPSProofs.CheckerboardSevenBondProbability
import PEPSProofs.ReadoutDeletionEightShapeLogCheck

/-! Rational logarithm bounds with automatic binary scaling and outward rounding. Reuse the existing atanh remainder. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096
local notation "W" => ReadoutEightWindow

def logInterval (x : ℚ) := readoutEightLogBounds x (Int.log 2 x)

theorem logInterval_sound {x : ℚ} (hx : 0 < x) :
    ((logInterval x).1 : ℝ) ≤ Real.log x ∧ Real.log x ≤ ((logInterval x).2 : ℝ) := by
  apply readoutEight_logBounds_enclosed
  apply (one_le_div (by positivity : 0 < (2 : ℚ) ^ Int.log 2 x)).mpr
  simpa using Int.zpow_log_le_self (by decide : 1 < (2 : ℕ)) hx

def roundBelow (x : ℚ) : ℚ := (⌊x * 1000000000000⌋ : ℚ) / 1000000000000

theorem roundBelow_le (x : ℚ) : roundBelow x ≤ x := by
  exact (div_le_iff₀ (by norm_num : (0 : ℚ) < 1000000000000)).mpr (Int.floor_le _)

/-- Preserve positivity even for a future input below one unit in the last place. -/
def probabilityFloor (x : ℚ) := if 0 < roundBelow x then roundBelow x else x

theorem probabilityFloor_bounds {x : ℚ} (hx : 0 < x) :
    0 < probabilityFloor x ∧ probabilityFloor x ≤ x := by
  unfold probabilityFloor
  split
  · exact ⟨by assumption, roundBelow_le x⟩
  · exact ⟨hx, le_rfl⟩

def logBelow (x : ℚ) : ℚ :=
  if x = 1 then 0 else roundBelow (logInterval (probabilityFloor x)).1

theorem logBelow_le {x : ℚ} (hx : 0 < x) : (logBelow x : ℝ) ≤ Real.log x := by
  unfold logBelow
  split
  · rename_i he
    simp [he]
  obtain ⟨hp, hle⟩ := probabilityFloor_bounds hx
  exact (Rat.cast_le.mpr (roundBelow_le _)).trans ((logInterval_sound hp).1.trans
    (Real.log_le_log (Rat.cast_pos.mpr hp) (Rat.cast_le.mpr hle)))

/-- The coefficient may be negative, in particular for a signed turn. -/
def logTermBelow (c x : ℚ) :=
  roundBelow (readoutEightScaleInterval c (logInterval x)).1

theorem logTermBelow_le (c : ℚ) {x : ℚ} (hx : 0 < x) :
    (logTermBelow c x : ℝ) ≤ (c : ℝ) * Real.log x := by
  exact (Rat.cast_le.mpr (roundBelow_le _)).trans
    (readoutEight_scaleInterval_enclosed c _ (logInterval_sound hx)).1

def stripQ (i : Fin 12) (c : Bool) (w : W) :=
  logBelow (probabilityQ i c w) / (stripHeight i : ℚ)

theorem stripQ_le (i : Fin 12) (c : Bool) (w : W) :
    (stripQ i c w : ℝ) ≤ exactScores sevenStrips i c w := by
  rw [stripQ, Rat.cast_div, Rat.cast_natCast, stripLog_eq]
  exact div_le_div_of_nonneg_right (logBelow_le (probabilityQ_pos i c w)) (by positivity)

def stripPairQ (i : Fin 12) (c : Bool) (w : W) :=
  (stripQ i c (w ∘ readoutEightWindowSymmetry 2) +
    stripQ i c (w ∘ readoutEightWindowSymmetry 6)) / 2

theorem stripPairQ_le (i : Fin 12) (c : Bool) (w : W) :
    (stripPairQ i c w : ℝ) ≤ stripAt (exactScores sevenStrips) i c w := by
  unfold stripPairQ stripAt
  push_cast
  exact div_le_div_of_nonneg_right (add_le_add (stripQ_le _ _ _) (stripQ_le _ _ _))
    (by norm_num)

theorem stripQ_example :
    stripQ 3 false ![0,2,2,0,0,0,1,1,0] = -1641493560925 / 3000000000000 := by
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardSeven
