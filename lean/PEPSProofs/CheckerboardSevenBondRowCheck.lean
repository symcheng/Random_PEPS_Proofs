import PEPSProofs.CheckerboardSevenBondNumerators

/-! An exact natural-number test for the two-color spin columns. Keep separate
positive scales on both sides, even when 2*i < d. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

local notation "rep" => wickEightSixRepresentative
local notation "unitScale" => (10000000 : ℕ)

def factorNumerator (g : GaugeTable) (c : Bool) (d i : ℕ) (b : WickEightSixOrbitIndex) : ℕ :=
  let s := wickSpinLength (rep b)
  spinDimension c ^ (7 - s) * 7 ^ ((7 - s) * (4 - d)) * g c b ^ (d - i)

def factorScale (c : Bool) (d i : ℕ) : ℕ :=
  spinDimension c ^ 7 * 7 ^ (5 * (4 - d)) * unitScale ^ (d - i)

variable (g : GaugeTable) (c : Bool) (d i : ℕ)

theorem spinDimension_pos : 0 < spinDimension c := by
  cases c <;> norm_num [spinDimension]

theorem factorNumerator_eq (b : WickEightSixOrbitIndex) :
    (factorNumerator g c d i b : ℚ) =
      factorScale c d i * rowFactor c d i (wickSpinLength (rep b)) (gaugeEntry g c b) := by
  let s := wickSpinLength (rep b)
  have h₂ : 2 ≤ s := wickEightSpinLength_two_le_of_mem (wickEightSixRepresentative_mem b)
  have h₇ : s ≤ 7 := wickEightSpinLength_le_seven _
  have hp : (0 : ℚ) < spinDimension c := Nat.cast_pos.mpr (spinDimension_pos c)
  have hp7 : (spinDimension c : ℚ) ^ 7 =
      (spinDimension c : ℚ) ^ (7 - s) * (spinDimension c : ℚ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel h₇]
  have hdim : (7 : ℚ) ^ (5 * (4 - d)) =
      7 ^ ((7 - s) * (4 - d)) * 7 ^ ((s - 2) * (4 - d)) := by
    rw [← pow_add, ← Nat.add_mul, show 7 - s + (s - 2) = 5 by omega]
  unfold factorNumerator factorScale rowFactor gaugeEntry
  push_cast
  rw [hp7, hdim, div_pow, inv_pow, inv_pow]
  dsimp only [s]
  field_simp

def rowNumerator (g : GaugeTable) (c : Bool) (d i : ℕ) (a : WickEightSixOrbitIndex) : ℕ :=
  ∑ b : WickEightSixOrbitIndex, factorNumerator g c d i b * massNumerator i a b

def rowScale (c : Bool) (d i : ℕ) : ℕ :=
  factorScale c d i * 7 ^ (14 * i)

theorem rowNumerator_eq (a : WickEightSixOrbitIndex) :
    (rowNumerator g c d i a : ℚ) = rowScale c d i * markedRow g c d i (rep a) := by
  rw [rowNumerator, Nat.cast_sum, rowScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc, markedRow_grouped, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Nat.cast_mul, factorNumerator_eq, massNumerator_eq, mul_assoc]

theorem rowScale_pos : 0 < rowScale c d i := by
  have hp := spinDimension_pos c
  unfold rowScale factorScale
  positivity

/-- The test uses the gauge at the opposite color of the parent and the
rounded-up cap in units of 1/10^7. It never divides by a gauge entry. -/
def rowCheck (g : GaugeTable) (c : Bool) (d i t : ℕ) (a : WickEightSixOrbitIndex) : Prop :=
  unitScale ^ (i + 1) * rowNumerator g c d i a ≤
    rowScale c d i * (t * g (!c) a ^ i)

theorem rowCheck_iff (t : ℕ) (a : WickEightSixOrbitIndex) :
    rowCheck g c d i t a ↔
      markedRow g c d i (rep a) ≤ (t : ℚ) / 10000000 * gaugeEntry g (!c) a ^ i := by
  have hs : (0 : ℚ) < rowScale c d i := Nat.cast_pos.mpr (rowScale_pos c d i)
  rw [rowCheck, ← Nat.cast_le (α := ℚ), gaugeEntry]
  push_cast
  rw [rowNumerator_eq, pow_succ, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
  rw [mul_comm (10000000 : ℚ), mul_left_comm, mul_le_mul_iff_right₀ hs, mul_comm]

theorem all_rowChecks_iff (t : ℕ) :
    (∀ a, rowCheck g c d i t a) ↔
      ∀ x ∈ wickEightSpinStates,
        markedRow g c d i x ≤ (t : ℚ) / 10000000 * gauge g (!c) x ^ i := by
  rw [markedRows_iff]
  exact forall_congr' (rowCheck_iff g c d i t)

def spinColumns : Finset (Bool × ℕ × ℕ) :=
  Finset.univ ×ˢ ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 2).filter fun z ↦ z.2 ≤ z.1)

theorem mem_spinColumns : (c, d, i) ∈ spinColumns ↔
    1 ≤ d ∧ d ≤ 4 ∧ 1 ≤ i ∧ i ≤ min d 2 := by
  rw [spinColumns, Finset.mem_product, and_iff_right (Finset.mem_univ _), Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, le_min_iff]
  tauto

theorem spinColumns_card : spinColumns.card = 14 := by
  decide

end PEPSProofs.ReadoutBorn.CheckerboardSeven
