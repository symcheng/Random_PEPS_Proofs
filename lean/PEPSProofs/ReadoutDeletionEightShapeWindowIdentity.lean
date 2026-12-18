import PEPSProofs.ReadoutDeletionEightShapeScore

/-! Exact identities for the fully traced end of the D=6 shape argument. -/

namespace PEPSProofs.ReadoutBorn

private def freeWord : ReadoutEightWindow := fun _ ↦ 2

private theorem readoutEight_freeTerms_check :
    (readoutEightWindowTerms freeWord).all
      (fun t ↦ decide (t.1 = 0 ∨ readoutEightShapeLogArgument t.2 = 1)) = true := by
  decide +kernel

/-- Completely free windows carry no residual. -/
theorem readoutEight_windowResidual_free :
    readoutEightWindowResidual (fun _ ↦ 2) = 0 := by
  change readoutEightWindowResidual freeWord = 0
  have hTerm (t) (ht : t ∈ readoutEightWindowTerms freeWord) :
      readoutEightWindowTermReal t = 0 := by
    have hTest := List.all_eq_true.mp readoutEight_freeTerms_check t ht
    rcases of_decide_eq_true hTest with hc | ha
    · simp [readoutEightWindowTermReal, hc]
    · simp [readoutEightWindowTermReal, ha, Real.log_one]
  have hTerms : (readoutEightWindowTerms freeWord).map readoutEightWindowTermReal =
      (readoutEightWindowTerms freeWord).map (fun _ ↦ (0 : ℝ)) :=
    List.map_congr_left hTerm
  have hCorrection : readoutEightWindowCorrection freeWord = 0 := by decide +kernel
  simp [readoutEightWindowResidual, readoutEightWindowScore, hCorrection, hTerms, freeWord]

/-- The ordinary spin factor decreases when the moment exponent increases
from (999/1000) to (1), as used in the direct Born proof. -/
theorem readoutEight_ordinary_spin_log_s1_le (n b : ℕ) :
    (1 / 4 : ℝ) * n * Real.log (1042 / 4000) +
      (1 / 8 : ℝ) * b * Real.log (1335 / 1042) - (1 / 2 : ℝ) * b * Real.log 6 ≤
    (999 / 4000 : ℝ) * n * Real.log (1042 / 4000) +
      (999 / 8000 : ℝ) * b * Real.log (1335 / 1042) - (999 / 2000 : ℝ) * b * Real.log 6 := by
  have hArea : Real.log (1042 / 4000) ≤ 0 :=
    Real.log_nonpos (by norm_num) (by norm_num)
  have hBoundary : Real.log (1335 / 1042) ≤ 4 * Real.log 6 := calc
    _ ≤ Real.log ((6 : ℝ) ^ (4 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
    _ = _ := by simpa only [Nat.cast_ofNat] using (Real.log_pow (6 : ℝ) 4)
  have hN := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hArea
  have hB := mul_le_mul_of_nonneg_left hBoundary (Nat.cast_nonneg (α := ℝ) b)
  linarith

end PEPSProofs.ReadoutBorn
