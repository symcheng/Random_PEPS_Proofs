import PEPSProofs.CheckerboardSevenBondRows

/-! Clear the 7^14 denominator before powering an edge. Only the signed
inclusion-exclusion sum needs integers, all row entries are natural numbers. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "rep" => wickEightSixRepresentative

theorem freeValue_empty (x y : WickEightSpin) :
    freeValue 7 x y ∅ = ((7 : ℚ)⁻¹) ^ (wickSpinLength x + wickSpinLength y) := by
  apply Rat.cast_injective (α := ℂ)
  rw [← freePairs_value, free_empty_value]
  push_cast
  rfl

def freeNumerator (x y : WickEightSpin) (P : Pattern) : ℕ :=
  if P = ∅ then 7 ^ (14 - (wickSpinLength x + wickSpinLength y))
  else 7 ^ (loops (wiring x y P) + 2 * P.card - 2)

theorem freeNumerator_eq (x y : WickEightSpin) (P : Pattern) :
    (freeNumerator x y P : ℚ) = 7 ^ 14 * freeValue 7 x y P := by
  by_cases h : P = ∅
  · subst P
    have hx := wickEightSpinLength_le_seven x
    have hy := wickEightSpinLength_le_seven y
    rw [freeNumerator, ite_eq_left rfl, freeValue_empty, inv_pow, ← div_eq_mul_inv,
      eq_div_iff (by positivity)]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have ht := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have hu := Finset.card_le_univ P
  rw [Fintype.card_fin] at hu
  rw [freeNumerator, ite_eq_right h, freeValue, ← mul_div_assoc, eq_div_iff (by positivity)]
  push_cast
  rw [← pow_add, ← pow_add]
  congr 1
  omega

def sectorNumerator (x y : WickEightSpin) (I : Pattern) : ℤ :=
  ∑ P ∈ I.powerset, (-1 : ℤ) ^ (I.card - P.card) * freeNumerator x y P

theorem sectorNumerator_eq (x y : WickEightSpin) (I : Pattern) :
    (sectorNumerator x y I : ℚ) = 7 ^ 14 * sectorValue 7 x y I := by
  rw [sectorNumerator, sectorValue, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [freeNumerator_eq, mul_left_comm]

def kernelNumerator (x y : WickEightSpin) : ℕ :=
  ∑ I : Pattern, (sectorNumerator x y I).natAbs

theorem kernelNumerator_eq (x y : WickEightSpin) :
    (kernelNumerator x y : ℚ) = 7 ^ 14 * kernelValue 7 x y := by
  rw [kernelNumerator, kernelValue, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Nat.cast_natAbs, Int.cast_abs, sectorNumerator_eq, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 7 ^ 14)]

def massNumerator (i : ℕ) (a b : WickEightSixOrbitIndex) : ℕ :=
  ∑ y ∈ wickEightOrbit (rep b), kernelNumerator (rep a) y ^ i

theorem massNumerator_eq (i : ℕ) (a b : WickEightSixOrbitIndex) :
    (massNumerator i a b : ℚ) = orbitMass i a b := by
  rw [massNumerator, orbitMass, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Nat.cast_pow, kernelNumerator_eq]

end PEPSProofs.ReadoutBorn.CheckerboardSeven
