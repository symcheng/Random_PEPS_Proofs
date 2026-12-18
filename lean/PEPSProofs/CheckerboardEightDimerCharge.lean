import PEPSProofs.CheckerboardEightRemainder
import PEPSProofs.CheckerboardEightSingleton

/-! Each endpoint contributes one mark if it is in the permitted color.
For i ≤ j and j ≥ 2 the Beta bound splits into two existing singleton estimates. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardEight

open scoped ENNReal

def dim (i m : ℕ) := (2 - m) * 8 ^ i

def radial (i m : ℕ) : ℝ := inverseFourth (dim i m)

def charge (i j m n : ℕ) : ℝ :=
  if j = 1 then (pairCap (if m + n = 0 then 16 else 8) : ℝ)
  else radial (i + 1) m * radial j n

theorem dim_eight {i m : ℕ} (hi : 1 ≤ i) (hm : m ≤ 1) : 8 ≤ dim i m := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 8) hi
  exact (by simpa using h : 8 ≤ 8 ^ i).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem radial_one {i m : ℕ} (hi : 1 ≤ i) (hm : m ≤ 1) : 1 ≤ radial i m :=
  inverseFourth_one_le (by exact_mod_cast (by have := dim_eight hi hm; omega : 4 < dim i m))

theorem charge_active (ht : SmallChecked) {i j m n : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hmn : m + n ≤ 1) :
    readoutDimerDimensionMoment (dim i m) (dim j n) 8 4 ≤ ENNReal.ofReal (charge i j m n) := by
  unfold charge
  split
  · subst j
    have : i = 1 := by omega
    subst i
    rcases (show (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) by omega)
      with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact small_dimer ht (Or.inr rfl)
    · exact small_dimer ht (Or.inl rfl)
    rw [readoutDimerDimensionMoment_swap]
    exact small_dimer ht (Or.inl rfl)
  have ha := dim_eight (m := m) hi (by omega)
  have hb := dim_eight (m := n) (hi.trans hij) (by omega)
  rw [radial, radial, show dim (i + 1) m = dim i m * 8 by simp [dim, pow_succ, mul_assoc]]
  exact CheckerboardNine.dimer_beta (by omega) (by omega) (by decide)

theorem charge_inactive {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    radial (i + 1) 1 ≤ charge i j 1 0 := by
  unfold charge
  split
  · have : i = 1 := by omega
    subst i
    norm_num [radial, dim, inverseFourth, pairCap]
  exact le_mul_of_one_le_right (zero_le_one.trans (radial_one (by omega) le_rfl))
    (radial_one (hi.trans hij) (by decide))

theorem radial_single {i m : ℕ} (hi : 2 ≤ i) (hj : i ≤ 4) (hm : m ≤ 1) :
    radial i 0 * radial i m ≤ blockFee 1 i m ^ 4 := by
  simpa only [radial, dim, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : m ≤ 2),
    Nat.sub_zero, Nat.cast_ofNat] using single_bound hi hj hm

theorem charge_pair {i j m n : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ 3) (hmn : m + n = 1) :
    charge i j 0 0 * charge i j m n ≤ blockFee 2 (i + j + 1) 1 ^ 4 := by
  by_cases h : j = 1
  · have : i = 1 := by omega
    subst i
    subst j
    refine le_trans ?_ (lower_fourth (by norm_num [logFee]))
    norm_num [charge, pairCap, hmn, logFee, taylorFive]
  have h₁ := radial_single (i := i+1) (m := m) (by omega) (by omega) (by omega)
  have h₂ := radial_single (i := j) (m := n) (by omega) (by omega) (by omega)
  have hn : 0 ≤ radial j 0 * radial j n :=
    mul_nonneg (zero_le_one.trans (radial_one (by omega) (by decide)))
      (zero_le_one.trans (radial_one (by omega) (by omega)))
  simp only [charge, ite_eq_right h]
  rw [mul_mul_mul_comm]
  refine (mul_le_mul h₁ h₂ hn (by unfold blockFee; positivity)).trans_eq ?_
  rw [← mul_pow, block_add, hmn, show i + 1 + j = i + j + 1 by omega]

theorem pay_pair {i j m n : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3)
    (hmn : m + n = 1) :
    ENNReal.ofReal (charge i j m n) * ENNReal.ofReal (charge i j 0 0) ≤
      ENNReal.ofReal (blockFee 2 (i + j + 1) 1) ^ (4 : ℕ) := by
  have hp : 0 ≤ charge i j 0 0 := by
    unfold charge
    split
    · norm_num [pairCap]
    exact mul_nonneg (zero_le_one.trans (radial_one (by omega) (by decide)))
      (zero_le_one.trans (radial_one (by omega) (by decide)))
  rw [mul_comm, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_pow (by unfold blockFee; positivity)]
  exact ENNReal.ofReal_le_ofReal (charge_pair hi hij hj hmn)

end PEPSProofs.ReadoutBorn.CheckerboardEight
