import PEPSProofs.CheckerboardSevenGiftDimer98SmallRecipientRawTable
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBell
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace

/-! The existing 98-column spectral cache and the verified seven-row
Bell coefficients evaluate the moments of the singly gifted angle. -/

open MeasureTheory
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private def smallRecipient98DimerRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((98 : ℕ).ascFactorial k : ℚ) * dimerAveragedBellTable 7 7 98 2 7 k

noncomputable def smallRecipient98VerifiedRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((98 : ℕ).ascFactorial k : ℚ) *
    ((smallRecipientBellRows k).map fun r ↦ r.2 * singleGiftDimerCertifiedTraceProduct r.1).sum

theorem smallRecipient98VerifiedRawMoment_eq (k : ℕ) (hk : k ≤ 16) :
    smallRecipient98VerifiedRawMoment k = smallRecipient98DimerRawMoment k := by
  have hBell :
      ((smallRecipientBellRows k).map fun r ↦ r.2 * singleGiftDimerCertifiedTraceProduct r.1).sum =
        dimerFastCachedBellTable 7 7 98 2 7 k := by
    change ((smallRecipientBellRows k).map (fun r ↦ r.2 * singleGiftDimerCertifiedTraceProduct r.1)).sum =
      ((dimerFastBellRows 7 k).map (fun r ↦ r.2 *
        (dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1))).sum
    simp only [singleGiftDimerCertifiedTraceProduct_eq, ← smallRecipientBellRows_eq k hk]
  simp only [smallRecipient98VerifiedRawMoment, smallRecipient98DimerRawMoment, hBell,
    dimerFastCachedBellTable_eq (D := 7) (b := 98) (K := 2) (c := 7)
      (by decide) (by decide) (by decide) (by decide)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem smallRecipient98RawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    smallRecipient98RawCertificate k = smallRecipient98VerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

/-- The exact rational entries are the moments of the actual compressed
98-column Gaussian angle through degree sixteen. -/
theorem smallRecipient98RawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    (∫⁻ z : DimerSpectralSample 7 7 98 2 7, ENNReal.ofReal (dimerSpectralAngle z ^ k)
      ∂dimerSpectralLaw 7 7 98 2 7) = ENNReal.ofReal (smallRecipient98RawCertificate k : ℝ) := by
  rw [smallRecipient98RawCertificate_evaluation k hk, smallRecipient98VerifiedRawMoment_eq k hk]
  have h := dimerSpectralAngle_nat_lintegral_eq_table (a := 7) (D := 7) (b := 98) (K := 2) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) k
  simpa only [smallRecipient98DimerRawMoment, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, show 7 * 2 = 14 by decide, show 7 * 14 = 98 by decide, Nat.cast_ofNat] using h

#print axioms smallRecipient98VerifiedRawMoment_eq
#print axioms smallRecipient98RawCertificate_evaluation
#print axioms smallRecipient98RawCertificate_eq_moment

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
