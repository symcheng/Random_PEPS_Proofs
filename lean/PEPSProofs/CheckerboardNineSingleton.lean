import PEPSProofs.ReadoutDeletionCharge
import PEPSProofs.LargeBondFrontierCertificate

/-! The six ordinary singleton and two true-leaf tariffs for D = 9 in
ext:thm:directprofiles. One physical row marks a measured endpoint,
two give the minimum traced rank. Larger shapes use monotonicity. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

open FrontierFive (inverseSecond)

def corePrice (i m : ℕ) : ℝ :=
  1032409 / 1000000 / (1013760 / 1000000) ^ (i - 2) * (1023791 / 1000000) ^ m

def leafPrice (m : ℕ) : ℚ := 1191177 / 1000000 * (1101947 / 1000000) ^ m

theorem core_base {i m : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 4) (hm : m ≤ 1) :
    inverseFourth (2 * (9 : ℝ) ^ i) * inverseFourth ((2 - (m : ℝ)) * 9 ^ i) ≤
      corePrice i m ^ 4 := by
  interval_cases i <;> interval_cases m <;> norm_num [inverseFourth, corePrice]

theorem core {i m : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 4) (hm : m ≤ 1)
    {x y : ℝ} (hx : 2 * (9 : ℝ) ^ i ≤ x) (hy : (2 - (m : ℝ)) * 9 ^ i ≤ y) :
    inverseFourth x * inverseFourth y ≤ corePrice i m ^ 4 := by
  have h : 9 ^ 2 ≤ (9 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi
  have hu : 4 < 2 * (9 : ℝ) ^ i := by linarith
  have hv : 4 < (2 - (m : ℝ)) * 9 ^ i := by
    interval_cases m <;> norm_num <;> linarith
  refine le_trans ?_ (core_base hi hi' hm)
  exact mul_le_mul (inverseFourth_weakly_decreasing hu hx)
    (inverseFourth_weakly_decreasing hv hy)
    (zero_le_one.trans (inverseFourth_one_le (hv.trans_le hy)))
    (zero_le_one.trans (inverseFourth_one_le hu))

theorem leaf_base {m : ℕ} (hm : m ≤ 1) :
    inverseSecond 18 * inverseSecond ((2 - (m : ℚ)) * 9) ≤ leafPrice m ^ 2 := by
  interval_cases m <;> norm_num [inverseSecond, leafPrice]

theorem leaf {m : ℕ} (hm : m ≤ 1) {x y : ℚ}
    (hx : 18 ≤ x) (hy : (2 - (m : ℚ)) * 9 ≤ y) :
    inverseSecond x * inverseSecond y ≤ leafPrice m ^ 2 := by
  have h : 2 < (2 - (m : ℚ)) * 9 := by interval_cases m <;> norm_num
  have hy₁ : 0 < y - 1 := by linarith
  have hy₂ : 0 < y - 2 := by linarith
  refine le_trans ?_ (leaf_base hm)
  exact mul_le_mul (LargeBondFrontier.Regime.inverseSecond_le (by norm_num) hx)
    (LargeBondFrontier.Regime.inverseSecond_le h hy)
    (by unfold inverseSecond; positivity) (by norm_num [inverseSecond])

end PEPSProofs.ReadoutBorn.CheckerboardNine
