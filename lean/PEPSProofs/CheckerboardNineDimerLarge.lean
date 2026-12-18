import PEPSProofs.CheckerboardNineDimerBeta
import PEPSProofs.ReadoutDeletionEightDimerDimensionTariff
import PEPSProofs.CheckerboardNineDimerTable

/-! Paired fourth moments for the 24 independent sampling rows with i+j ≥ 3.
The two (1,1) endpoint shapes need a separate angular estimate. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open scoped ENNReal

theorem dim_lower {i m : ℕ} (hi : 1 ≤ i) (hm : m ≤ 1) : 9 ≤ dim i m := by
  have h : 9 ^ 1 ≤ (9 : ℕ) ^ i := Nat.pow_le_pow_right (by decide) hi
  exact (by simpa using h : 9 ≤ 9 ^ i).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem broad_cast {a b : ℕ} (ha : 9 ≤ a) (hb : 9 ≤ b) :
    (broad a b : ℝ) = inverseFourth (min a b * 9 : ℕ) * inverseFourth (max a b : ℕ) := by
  rw [inverseFourth_eq _ (by exact_mod_cast (by omega : 4 < min a b * 9)),
    inverseFourth_eq _ (by exact_mod_cast (by omega : 4 < max a b))]
  simp only [broad, RationalPercolation.inverseFourth, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_sub, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]

theorem broad_le {a b : ℕ} (ha : 9 ≤ a) (hb : 9 ≤ b) :
    readoutDimerDimensionMoment a b 9 4 ≤ ENNReal.ofReal (broad a b : ℝ) := by
  have h : readoutDimerDimensionMoment a b 9 4 =
      readoutDimerDimensionMoment (min a b) (max a b) 9 4 := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    rw [min_eq_right h, max_eq_left h, readoutDimerDimensionMoment_swap]
  rw [h]
  have hu : 4 < min a b * 9 := by omega
  have hv : 4 < max a b := by omega
  rw [broad_cast ha hb]
  exact dimer_beta hu hv (by decide)

theorem broad_nonneg {a b : ℕ} (ha : 9 ≤ a) (hb : 9 ≤ b) : 0 ≤ (broad a b : ℝ) := by
  have hu : 4 < ((min a b * 9 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < min a b * 9)
  have hv : 4 < ((max a b : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < max a b)
  rw [broad_cast ha hb]
  exact mul_nonneg (zero_le_one.trans (inverseFourth_one_le hu)) (zero_le_one.trans (inverseFourth_one_le hv))

theorem large_pair {i j m n : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hij : 3 ≤ i + j) (hmn : m + n ≤ 1) :
    readoutDimerDimensionMoment (dim i 0) (dim j 0) 9 4 *
      readoutDimerDimensionMoment (dim i m) (dim j n) 9 4 ≤
      ENNReal.ofReal ((pairPrice i j m n : ℝ) ^ 4) := by
  have h₁ := dim_lower hi (by decide : 0 ≤ 1)
  have h₂ := dim_lower hj (by decide : 0 ≤ 1)
  have h₃ := dim_lower (m := m) hi (by omega)
  have h₄ := dim_lower (m := n) hj (by omega)
  have h := large_rows i (by simp; omega) j (by simp; omega) hij
    m (by simp; omega) n (by simp; omega) hmn
  refine (mul_le_mul' (broad_le h₁ h₂) (broad_le h₃ h₄)).trans ?_
  rw [← ENNReal.ofReal_mul (broad_nonneg h₁ h₂)]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

theorem reduce_to_nine {i j m n a b D : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hmn : m + n ≤ 1) (ha : dim i m ≤ a) (hb : dim j n ≤ b) (hD : 9 ≤ D) :
    readoutDimerDimensionMoment a b D 4 ≤
      readoutDimerDimensionMoment (dim i m) (dim j n) 9 4 := by
  exact readoutDimerDimensionMoment_mono
    (lt_of_lt_of_le (by decide) (dim_lower hi (by omega)))
    (lt_of_lt_of_le (by decide) (dim_lower hj (by omega))) (by decide) ha hb hD (by norm_num)

end PEPSProofs.ReadoutBorn.CheckerboardNine
