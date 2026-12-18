import PEPSProofs.BiasConstantLogTail
import PEPSProofs.TorusPrefixCost

/-! Finite radius selection in `bias:thm:constant`. Even a scan of all
radii up to the side length costs only O(N) arithmetic operations. -/

open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic)
open TNLean.PEPS (TorusVertex)

noncomputable section

namespace PEPSProofs.BiasConstant

open TorusArithmetic

/-- Check radii k, k−1, ..., 1. A smaller passing radius replaces the
previous choice b. Each test uses a power, eight operations with rational
constants and the tolerances, and one comparison. -/
def scanRadius (N C : ℕ) (ε η : ℝ) : ℕ → ℕ → Arithmetic ℕ
  | 0, b => pure b
  | k + 1, b => do
    let p ← realPower (499 / 500) (k + 1)
    let pass ← WriterT.mk (decide ((N : ℝ) * C * (4 * p * (500 * ↑(k + 1) + 250000)) ≤ ε * η / 2),
      Multiplicative.ofAdd 9)
    scanRadius N C ε η k (if pass then k + 1 else b)

def scanCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 1 + (9 + scanCount k)

theorem scanCount_le (k : ℕ) : scanCount k ≤ k * (k + 9) := by
  induction k with
  | zero => simp [scanCount]
  | succ k ih =>
    rw [scanCount]
    nlinarith

private theorem test_eq (N C k : ℕ) (ε η : ℝ) :
    ((N : ℝ) * C * (4 * (499 / 500 : ℝ) ^ k * (500 * k + 250000)) ≤ ε * η / 2) ↔
      radiusTest N C k ε η := by
  have h : shellTail k = 4 * (499 / 500 : ℝ) ^ k * (500 * k + 250000) := by
    unfold shellTail
    ring
  rw [radiusTest, h]

variable {N C r : ℕ} {ε η : ℝ}

theorem run_scanRadius (hr : 0 < r) (ht : radiusTest N C r ε η)
    (hfirst : ∀ s, 0 < s → radiusTest N C s ε η → r ≤ s) (k b : ℕ) :
    (scanRadius N C ε η k b).run =
      (if r ≤ k then r else b, Multiplicative.ofAdd (scanCount k)) := by
  induction k generalizing b with
  | zero =>
    rw [scanRadius, TNLean.MPS.AreaLaw.RationalContractionCost.run_pure, scanCount,
      ite_eq_right (Nat.not_le_of_gt hr)]
  | succ k ih =>
    rw [scanRadius, TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, run_realPower]
    dsimp only
    rw [TNLean.MPS.AreaLaw.RationalContractionCost.run_bind, WriterT.run_mk]
    dsimp only
    rw [ih, scanCount]
    refine Prod.ext ?_ rfl
    dsimp only
    by_cases h : r ≤ k
    · rw [ite_eq_left h, ite_eq_left (Nat.le_succ_of_le h)]
    rw [ite_eq_right h]
    split
    · rename_i hpass
      have he := hfirst _ (Nat.succ_pos k) ((test_eq _ _ _ _ _).mp (of_decide_eq_true hpass))
      rw [ite_eq_left he]
      omega
    · rename_i hfail
      apply Eq.symm
      apply ite_eq_right
      intro he
      have hkr : k + 1 = r := by omega
      exact hfail (decide_eq_true ((test_eq _ _ _ _ _).mpr (hkr.symm ▸ ht)))

/-- If the first admissible radius exceeds the side length, replacing
it by L keeps the same exact-contraction branch. -/
theorem capped_estimate {L : ℕ} [NeZero L] [Fact (1 < L)] (F : Finset (TorusVertex L L) → ℝ)
    (scale : ℝ) (r : ℕ) : estimate F scale (min r L) = estimate F scale r := by
  rcases le_total r L with h | h
  · rw [min_eq_left h]
  · have hr : useLocalPrefix L r = false := by simp [useLocalPrefix]; omega
    have hL : useLocalPrefix L L = false := by simp [useLocalPrefix]; omega
    simp only [min_eq_right h, estimate, hr, hL, Bool.false_eq_true, ↓reduceIte]

end PEPSProofs.BiasConstant
