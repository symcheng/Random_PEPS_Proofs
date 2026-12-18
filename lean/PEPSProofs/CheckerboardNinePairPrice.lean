import PEPSProofs.CheckerboardNineOrdinary
import PEPSProofs.CheckerboardNineDimerPairs

/-! Match the matrix and inactive-endpoint tariffs with the ordinary deletion cost. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open scoped ENNReal

theorem block_pair (i j m n : ℕ) :
    blockFee 2 (i + j + 1) (m + n) = (pairPrice i j m n : ℝ) := by
  have he : (2 : ℝ) * ↑(2 : ℕ) - ↑(i + j + 1) =
      ↑(3 - (i + j) : ℕ) - ↑(i + j - 3 : ℕ) := by
    rcases le_total (i + j) 3 with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
      push_cast
      ring
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring
  unfold blockFee pairPrice
  rw [he, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  push_cast
  rw [mul_div_assoc]

theorem inactive_broad {a b : ℕ} (ha : 9 ≤ a) (hb : 9 ≤ b) :
    inverseFourth (a * 9 : ℕ) ≤ (broad a b : ℝ) := by
  have hu : 4 < ((min a b * 9 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < min a b * 9)
  have hv : 4 < ((max a b : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < max a b)
  rw [broad_cast ha hb]
  exact (inverseFourth_weakly_decreasing hu
    (by exact_mod_cast Nat.mul_le_mul_right 9 (min_le_left a b) :
      ((min a b * 9 : ℕ) : ℝ) ≤ ((a * 9 : ℕ) : ℝ))).trans
    (le_mul_of_one_le_right (zero_le_one.trans (inverseFourth_one_le hu)) (inverseFourth_one_le hv))

theorem inactive_price {i j m : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hm : m ≤ 1) :
    readoutDimerDimensionMoment (dim i 0) (dim j 0) 9 4 *
        ENNReal.ofReal (inverseFourth (dim i m * 9 : ℕ)) ≤
      ENNReal.ofReal (blockFee 2 (i + j + 1) m) ^ (4 : ℕ) := by
  rw [show blockFee 2 (i + j + 1) m = (pairPrice i j m 0 : ℝ) from block_pair i j m 0,
    ← ENNReal.ofReal_pow (by unfold pairPrice; positivity)]
  by_cases h : 3 ≤ i + j
  · have h₁ := dim_lower hi (by decide : 0 ≤ 1)
    have h₂ := dim_lower hj (by decide : 0 ≤ 1)
    have h₃ := dim_lower hi hm
    have he := large_rows i (by simp; omega) j (by simp; omega) h
      m (by simp; omega) 0 (by simp) (by omega)
    refine (mul_le_mul' (broad_le h₁ h₂) (ENNReal.ofReal_le_ofReal (inactive_broad h₃ h₂))).trans ?_
    rw [← ENNReal.ofReal_mul (broad_nonneg h₁ h₂)]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast he)
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := by omega
  refine (mul_le_mul' (small_dimer (Or.inr rfl : 18 = 9 ∨ 18 = 18)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num [pairCap])]
  apply ENNReal.ofReal_le_ofReal
  interval_cases m <;> norm_num [dim, pairPrice, pairCap, inverseFourth]

theorem active_price {i j m n : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hmn : m + n ≤ 1) :
    readoutDimerDimensionMoment (dim i 0) (dim j 0) 9 4 *
        readoutDimerDimensionMoment (dim i m) (dim j n) 9 4 ≤
      ENNReal.ofReal (blockFee 2 (i + j + 1) (m + n)) ^ (4 : ℕ) := by
  rw [block_pair, ← ENNReal.ofReal_pow (by unfold pairPrice; positivity)]
  exact pair_base hi hi' hj hj' hmn

end PEPSProofs.ReadoutBorn.CheckerboardNine
