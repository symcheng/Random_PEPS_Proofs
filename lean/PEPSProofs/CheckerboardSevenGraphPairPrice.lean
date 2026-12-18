import PEPSProofs.CheckerboardSevenGraphPairOrder
import PEPSProofs.CheckerboardSevenTracedMixed

/-! Bound unmeasured black sites by the same one-row mixed estimate using row monotonicity. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.TracedDimer CheckerboardSeven
open SevenDimerCertificate (dimerBlock)

variable {i j : Fin 3} {k : ℕ}

theorem pair_capacity (hk : k ≤ (dimerBlock i j).capacity) : k ≤ 2 := by
  change k ≤ 1 * (4 - (i.val + 1) - 1) at hk
  omega

theorem dimer_rows {a a' b : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ a') (hk : k ≤ 2) :
    dimerMoment a' b k ≤ dimerMoment a b k := by
  have hr : (1 : ℝ) ≤ 8 / 3 := by norm_num
  interval_cases k
  · exact readoutDimerDimensionMoment_le_left ha hle b 7 hr
  · exact one_mono hr ha hb hle le_rfl
  · exact two_mono hr ha hb hle le_rfl

theorem pair_mixed_rows (hk : k ≤ (dimerBlock i j).capacity) (q : Option (Fin 2)) :
    dimerMoment (rowCount q * 7 ^ (i.val + 1)) (2 * 7 ^ (j.val + 1)) k ≤ nativeMixed (dimerBlock i j) k := by
  change _ ≤ dimerMoment (1 * 7 ^ (i.val + 1)) (1 * (2 * 7 ^ (j.val + 1))) k
  rw [one_mul, one_mul]
  exact dimer_rows (by positivity) (by positivity)
    (Nat.le_mul_of_pos_left _ (rows_pos _)) (pair_capacity hk)

theorem pair_trace_rows (i j : Fin 3) (k : ℕ) :
    dimerMoment (2 * 7 ^ (i.val + 1)) (2 * 7 ^ (j.val + 1)) k =
      nativeTrace (dimerBlock i j) k := by
  change _ = dimerMoment (2 * 7 ^ (i.val + 1)) (1 * (2 * 7 ^ (j.val + 1))) k
  rw [one_mul]

end PEPSProofs.ReadoutBorn.SevenBoundary
