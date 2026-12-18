import PEPSProofs.CheckerboardNineDimerLarge
import PEPSProofs.CheckerboardNineDimerSmall

/-! All 27 allowed pairs of fourth inverse moments for the independent
sampling profile. The two endpoints cannot both be measured. -/

open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

theorem first_pair {m n : ℕ} (hmn : m + n ≤ 1) :
    readoutDimerDimensionMoment (dim 1 0) (dim 1 0) 9 4 *
      readoutDimerDimensionMoment (dim 1 m) (dim 1 n) 9 4 ≤
      ENNReal.ofReal ((pairPrice 1 1 m n : ℝ) ^ 4) := by
  have h := small_dimer (Or.inr rfl : 18 = 9 ∨ 18 = 18)
  have h' := small_dimer (Or.inl rfl : 9 = 9 ∨ 9 = 18)
  have hmn' : m = 0 ∧ n = 0 ∨ m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1 := by omega
  have hm : readoutDimerDimensionMoment (dim 1 m) (dim 1 n) 9 4 ≤
      ENNReal.ofReal (pairCap (dim 1 (m + n)) : ℝ) := by
    rcases hmn' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h'
    rw [readoutDimerDimensionMoment_swap]
    exact h'
  refine (mul_le_mul' h hm).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num [pairCap])]
  apply ENNReal.ofReal_le_ofReal
  rcases hmn' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [dim, pairPrice, pairCap]

theorem pair_base {i j m n : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hmn : m + n ≤ 1) :
    readoutDimerDimensionMoment (dim i 0) (dim j 0) 9 4 *
      readoutDimerDimensionMoment (dim i m) (dim j n) 9 4 ≤
      ENNReal.ofReal ((pairPrice i j m n : ℝ) ^ 4) := by
  by_cases h : 3 ≤ i + j
  · exact large_pair hi hi' hj hj' h hmn
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := by omega
  exact first_pair hmn

theorem pair {i j m n D A B a b : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hmn : m + n ≤ 1) (hD : 9 ≤ D) (hA : dim i 0 ≤ A) (hB : dim j 0 ≤ B)
    (ha : dim i m ≤ a) (hb : dim j n ≤ b) :
    readoutDimerDimensionMoment A B D 4 * readoutDimerDimensionMoment a b D 4 ≤
      ENNReal.ofReal ((pairPrice i j m n : ℝ) ^ 4) := by
  exact (mul_le_mul' (reduce_to_nine hi hj (by decide : 0 + 0 ≤ 1) hA hB hD)
    (reduce_to_nine hi hj hmn ha hb hD)).trans (pair_base hi hi' hj hj' hmn)

theorem pair_quarter {i j m n D A B a b : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hmn : m + n ≤ 1) (hD : 9 ≤ D) (hA : dim i 0 ≤ A) (hB : dim j 0 ≤ B)
    (ha : dim i m ≤ a) (hb : dim j n ≤ b) :
    (readoutDimerDimensionMoment A B D 4 * readoutDimerDimensionMoment a b D 4) ^
      (1 / 4 : ℝ) ≤ ENNReal.ofReal (pairPrice i j m n : ℝ) := by
  have hp : 0 ≤ (pairPrice i j m n : ℝ) := by
    unfold pairPrice
    positivity
  refine (ENNReal.rpow_le_rpow (pair hi hi' hj hj' hmn hD hA hB ha hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  rw [ENNReal.ofReal_pow hp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end PEPSProofs.ReadoutBorn.CheckerboardNine
