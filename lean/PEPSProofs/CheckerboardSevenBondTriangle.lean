import PEPSProofs.CheckerboardSevenBondUndirected
import PEPSProofs.ReadoutWickEightLengthLookup

/-! Use the smaller child orbit and recover the reverse direction by exact balance. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "rep" => wickEightSixRepresentative
local notation "OI" => WickEightSixOrbitIndex

def triangleSide (a b : OI) : Bool := decide
  (wickEightSixOrbitSize b < wickEightSixOrbitSize a ∨
    wickEightSixOrbitSize b = wickEightSixOrbitSize a ∧ a.val ≤ b.val)

theorem triangleSide_swap {a b : OI} (h : triangleSide a b ≠ true) :
    triangleSide b a = true := by
  simp only [triangleSide, ne_eq, decide_eq_true_eq] at *
  omega

theorem childOrbit_pos (a : OI) : 0 < wickEightSixOrbitSize a := by
  rw [← wickEightSixOrbitSize_eq]
  exact Finset.card_pos.mpr ⟨_, wickEightOrbit_self _⟩

def fromTriangle (M : OI → OI → ℕ) (a b : OI) : ℕ :=
  if triangleSide a b then M a b
  else wickEightSixOrbitSize b * M b a / wickEightSixOrbitSize a

theorem fromTriangle_eq {i : ℕ} {M : OI → OI → ℕ}
    (hm : ∀ a b, triangleSide a b = true → M a b = massNumerator i a b) (a b : OI) :
    fromTriangle M a b = massNumerator i a b := by
  unfold fromTriangle
  split
  · exact hm _ _ ‹_›
  next h =>
    rw [hm b a (triangleSide_swap h), ← massNumerator_balance,
      Nat.mul_div_cancel_left _ (childOrbit_pos a)]

attribute [local irreducible] wickEightSixData wickEightSixRepresentative
  wickEightOrbit wickEightSixOrbitSize wickEightPackedLengthLookup massNumerator

def momentAt (i : ℕ) (m : ℕ × ℕ) : ℕ := if i = 1 then m.1 else m.2

def momentPair (a b : OI) : ℕ × ℕ := (massNumerator 1 a b, massNumerator 2 a b)

def triangleMoment (M : OI → OI → ℕ × ℕ) (i : ℕ) : OI → OI → ℕ :=
  fromTriangle fun a b ↦ momentAt i (M a b)

theorem triangleMoment_eq {M : OI → OI → ℕ × ℕ}
    (hM : ∀ a b, triangleSide a b = true → M a b = momentPair a b)
    {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ 2) (a b : OI) :
    triangleMoment M i a b = massNumerator i a b := by
  unfold triangleMoment
  refine fromTriangle_eq ?_ a b
  intro j k h
  rw [hM j k h]
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> rfl

def packedFactor (c : Bool) (d i : ℕ) (b : OI) : ℕ :=
  let s := wickEightPackedLengthLookup (wickEightPermCode (rep b))
  spinDimension c ^ (7 - s) * 7 ^ ((7 - s) * (4 - d)) * sevenGauge c b ^ (d - i)

theorem packedFactor_eq (c : Bool) (d i : ℕ) (b : OI) :
    packedFactor c d i b = factorNumerator sevenGauge c d i b := by
  unfold packedFactor factorNumerator
  rw [wickEightPackedLengthLookup_code]

def triangleRow (M : OI → OI → ℕ × ℕ) (c : Bool) (d i : ℕ) (a : OI) : ℕ :=
  ((List.finRange wickEightSixData.size).map fun b ↦
    packedFactor c d i b * triangleMoment M i a b).sum

theorem triangleRow_eq {M : OI → OI → ℕ × ℕ}
    (hM : ∀ a b, triangleSide a b = true → M a b = momentPair a b)
    {c : Bool} {d i : ℕ} (hz : (c, d, i) ∈ spinColumns) (a : OI) :
    triangleRow M c d i a = rowNumerator sevenGauge c d i a := by
  obtain ⟨_, _, hi, hj⟩ := (mem_spinColumns c d i).mp hz
  rw [triangleRow, rowNumerator, ← List.sum_toFinset _ (List.nodup_finRange _)]
  simp only [List.toFinset_finRange, packedFactor_eq, triangleMoment_eq hM hi (le_min_iff.mp hj).2]

def triangleTest (M : OI → OI → ℕ × ℕ) (c : Bool) (d i : ℕ) (a : OI) : Bool :=
  decide (10000000 ^ (i + 1) * triangleRow M c d i a ≤
    rowScale c d i * (spinCap c d i * sevenGauge (!c) a ^ i))

theorem spinChecks_of_triangle {M : OI → OI → ℕ × ℕ}
    (hM : ∀ a b, triangleSide a b = true → M a b = momentPair a b)
    (ht : ∀ z ∈ spinColumns, ∀ a, triangleTest M z.1 z.2.1 z.2.2 a = true) :
    SpinChecks := by
  intro c d i hz a
  have h : triangleTest M c d i a = true := ht (c, d, i) hz a
  rw [triangleTest, decide_eq_true_eq, triangleRow_eq hM hz] at h
  exact h

end PEPSProofs.ReadoutBorn.CheckerboardSeven
