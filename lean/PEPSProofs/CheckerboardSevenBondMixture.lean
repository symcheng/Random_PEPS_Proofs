import PEPSProofs.CheckerboardSevenBondInterval

/-! Round all fourteen local log scores downward before applying the nonnegative law weights. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096
local notation "W" => ReadoutEightWindow

def turnsQ (w : W) : ℚ :=
  (∑ i : Fin 8, (readoutEightWindowTurn (w ∘ readoutEightWindowSymmetry i) : ℚ)) / 8

theorem turnsQ_cast (w : W) : (turnsQ w : ℝ) = turnsAt w := by
  unfold turnsQ turnsAt
  push_cast
  rfl

def polygonQ (u : ℚ) (w : W) :=
  logTermBelow (readoutEightWindowBoundary w) (739 / 2000) +
  logTermBelow (turnsQ w / 4) u +
  logTermBelow (-(readoutEightWindowOccupied w : ℚ)) (1 + u * (35118 / 1000000))

theorem polygonQ_le {u : ℚ} (hu : 0 < u) (w : W) :
    (polygonQ u w : ℝ) ≤ polygonAt u w := by
  have hb := logTermBelow_le (readoutEightWindowBoundary w)
    (show (0 : ℚ) < 739 / 2000 by norm_num)
  have ht := logTermBelow_le (turnsQ w / 4) hu
  have ho := logTermBelow_le (-(readoutEightWindowOccupied w : ℚ))
    (show (0 : ℚ) < 1 + u * (35118 / 1000000) by positivity)
  unfold polygonQ polygonAt boundary occupied
  push_cast at hb ht ho ⊢
  rw [turnsQ_cast] at ht
  rw [sub_eq_add_neg, ← neg_mul]
  exact add_le_add (add_le_add hb ht) ho

def lawQ (c : Bool) (w : W) : Fin 14 → ℚ :=
  Fin.cases (polygonQ (4 / 5) w)
    (Fin.cases (polygonQ (9 / 10) w) (fun i ↦ stripPairQ i c w))

theorem lawQ_le (c : Bool) (w : W) (i : Fin 14) :
    (lawQ c w i : ℝ) ≤ lawAt (exactScores sevenStrips) c w i := by
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
  · have h := polygonQ_le (show (0 : ℚ) < 4 / 5 by norm_num) w
    push_cast at h
    exact h
  · have h := polygonQ_le (show (0 : ℚ) < 9 / 10 by norm_num) w
    push_cast at h
    exact h
  · exact stripPairQ_le k c w

def lawWeightQ (i : Fin 14) : ℚ :=
  ![6553272, 822835, 114603, 669099, 177987, 3832, 313206, 27405,
    668410, 538954, 15529, 16492, 49161, 29215] i / 10000000

theorem lawWeightQ_cast (i : Fin 14) : (lawWeightQ i : ℝ) = lawWeight i := by
  fin_cases i <;> norm_num [lawWeightQ, lawWeight]

def mixtureQ (c : Bool) (w : W) := ∑ i, lawQ c w i * lawWeightQ i

theorem mixtureQ_le (c : Bool) (w : W) :
    (mixtureQ c w : ℝ) ≤ localLaw (exactScores sevenStrips) c w := by
  simp only [mixtureQ, localLaw, Rat.cast_sum, Rat.cast_mul, lawWeightQ_cast]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (lawQ_le c w i) (law_weights.1 i)

end PEPSProofs.ReadoutBorn.CheckerboardSeven
