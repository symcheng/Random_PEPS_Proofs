import PEPSProofs.CheckerboardSevenBondMixture

/-! A single rational upper bound on the real cost of a colored window. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096
local notation "W" => ReadoutEightWindow

def coreQ (c : Bool) (w : W) : ℚ :=
  if covered w then
    ((if !c then 972623 else 331580) - 112545 / 2 * (along w).card) / 10000000
  else 0

theorem coreQ_cast (c : Bool) (w : W) : (coreQ c w : ℝ) = coreAt c w := by
  unfold coreQ coreAt siteCharge
  split_ifs <;> push_cast <;> rfl

def eulerQ (w : W) : ℚ :=
  388857 / 10000000 * (4 * (readoutEightWindowHoleFour w : ℚ) - turnsQ w)

theorem eulerQ_cast (w : W) : (eulerQ w : ℝ) = eulerAt w := by
  unfold eulerQ eulerAt
  push_cast
  rw [turnsQ_cast]

def driftQ (P Q : PotentialTable) (c : Bool) (w : W) : ℚ :=
  ((changeStrip P c (w ∘ readoutEightWindowSymmetry 2) : ℚ) +
   changeStrip P c (w ∘ readoutEightWindowSymmetry 6) +
   changeStrip (rowTable Q) c (w ∘ readoutEightWindowSymmetry 5) +
   changeStrip (rowTable Q) c (w ∘ readoutEightWindowSymmetry 1)) / 20000000

theorem driftQ_cast (P Q : PotentialTable) (c : Bool) (w : W) :
    (driftQ P Q c w : ℝ) = driftAt P Q c w := by
  unfold driftQ driftAt
  push_cast
  rfl

def spinQ (c : Bool) (w : W) : ℚ :=
  (if w 4 = 1 then (spinDual c (readoutEightWindowNeighborCount w 1).toNat : ℚ) / 10000000 else 0) +
  (437358 / 10000000 * readoutEightWindowBoundary w / 2 -
    logTermBelow ((readoutEightWindowBoundary w : ℚ) / 2) 7)

theorem spinQ_upper (c : Bool) (w : W) : spinAt c w ≤ (spinQ c w : ℝ) := by
  have h := logTermBelow_le ((readoutEightWindowBoundary w : ℚ) / 2)
    (show (0 : ℚ) < 7 by norm_num)
  unfold spinAt spinQ boundary
  push_cast at h ⊢
  apply add_le_add
  · split <;> push_cast <;> exact le_rfl
  · linarith only [h]

def windowQ (c : Bool) (w : W) : ℚ :=
  spinQ c w + coreQ c w - mixtureQ c w - (-10960 / 10000000) * readoutEightWindowOccupied w -
    eulerQ w + driftQ (sevenPotential false) (sevenPotential true) c w

theorem windowQ_upper (c : Bool) (w : W) :
    localScore (sevenPotential false) (sevenPotential true) (exactScores sevenStrips) c w ≤
      (windowQ c w : ℝ) := by
  unfold localScore windowQ occupied
  push_cast
  rw [coreQ_cast, eulerQ_cast, driftQ_cast]
  exact add_le_add (sub_le_sub (sub_le_sub
    (sub_le_sub (add_le_add (spinQ_upper c w) le_rfl) (mixtureQ_le c w)) le_rfl) le_rfl) le_rfl

def costTest (c : Bool) (w : W) : Bool :=
  decide (windowQ c w ≤ 1 / 1000000)

theorem costTest_sound (c : Bool) (w : W) (hc : costTest c w = true) :
    localScore (sevenPotential false) (sevenPotential true) (exactScores sevenStrips) c w ≤
      1 / 1000000 := by
  have h : windowQ c w ≤ 1 / 1000000 := of_decide_eq_true hc
  apply (windowQ_upper c w).trans
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr

theorem cost_example : costTest false ![0,2,2,0,0,0,1,1,0] = true := by
  decide +kernel

end PEPSProofs.ReadoutBorn.CheckerboardSeven
