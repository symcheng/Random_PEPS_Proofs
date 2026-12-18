import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateEarly
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateMiddle
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateLate
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellWorst

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private theorem singleGiftDimerBellCertificate_step (k : ℕ) (hk : k < 16) :
    dimerFastBellStep 49 k singleGiftDimerBellCertificateRows = singleGiftDimerBellCertificateRows (k+1) := by
  by_cases h₁ : k < 9
  · exact singleGiftDimerBellCertificate_step_Early k h₁
  by_cases h₂ : k < 13
  · exact singleGiftDimerBellCertificate_step_Middle k (by omega) h₂
  by_cases h₃ : k < 15
  · exact singleGiftDimerBellCertificate_step_Late k (by omega) h₃
  have hlast : k = 15 := by omega
  subst k
  exact singleGiftDimerBellCertificate_step_15

/-- The literal coefficients through degree sixteen are the outputs of
the exact Bell recurrence. Each equality uses only the preceding degree tables. -/
theorem singleGiftDimerBellCertificateRows_eq (k : ℕ) (hk : k ≤ 16) :
    dimerFastBellRows 49 k = singleGiftDimerBellCertificateRows k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [dimerFastBellRows]
      decide +kernel
    | succ k =>
      rw [dimerFastBellRows_eq_step_of 49 k singleGiftDimerBellCertificateRows]
      · exact singleGiftDimerBellCertificate_step k (by omega)
      · intro j hj
        exact ih j (by omega) (by omega)

#print axioms singleGiftDimerBellCertificateRows_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
