import PEPSProofs.CheckerboardSevenGiftDimer14SmallRecipientRawTable
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBell
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace

/-! The existing 14-column spectral cache and the verified seven-row
Bell coefficients evaluate the moments of the singly gifted angle. -/

open MeasureTheory
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

private def narrowSevenRowDimerRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((98 : ℕ).ascFactorial k : ℚ) * dimerAveragedBellTable 7 7 14 2 7 k

noncomputable def narrowSevenRowVerifiedRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((98 : ℕ).ascFactorial k : ℚ) *
    ((smallRecipientBellRows k).map fun r ↦ r.2 * narrowSingleGiftDimerCertifiedTraceProduct r.1).sum

theorem narrowSevenRowVerifiedRawMoment_eq (k : ℕ) (hk : k ≤ 16) :
    narrowSevenRowVerifiedRawMoment k = narrowSevenRowDimerRawMoment k := by
  have hBell :
      ((smallRecipientBellRows k).map fun r ↦ r.2 * narrowSingleGiftDimerCertifiedTraceProduct r.1).sum =
        dimerFastCachedBellTable 7 7 14 2 7 k := by
    change ((smallRecipientBellRows k).map (fun r ↦ r.2 * narrowSingleGiftDimerCertifiedTraceProduct r.1)).sum =
      ((dimerFastBellRows 7 k).map (fun r ↦ r.2 *
        (dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1))).sum
    simp only [narrowSingleGiftDimerCertifiedTraceProduct_eq, ← smallRecipientBellRows_eq k hk]
  simp only [narrowSevenRowVerifiedRawMoment, narrowSevenRowDimerRawMoment, hBell,
    dimerFastCachedBellTable_eq (D := 7) (b := 14) (K := 2) (c := 7)
      (by decide) (by decide) (by decide) (by decide)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrowSevenRowRawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    narrowSevenRowRawCertificate k = narrowSevenRowVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

/-- The exact rational entries are the moments of the actual compressed
14-column Gaussian angle through degree sixteen. -/
theorem narrowSevenRowRawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    (∫⁻ z : DimerSpectralSample 7 7 14 2 7, ENNReal.ofReal (dimerSpectralAngle z ^ k)
      ∂dimerSpectralLaw 7 7 14 2 7) = ENNReal.ofReal (narrowSevenRowRawCertificate k : ℝ) := by
  rw [narrowSevenRowRawCertificate_evaluation k hk, narrowSevenRowVerifiedRawMoment_eq k hk]
  have h := dimerSpectralAngle_nat_lintegral_eq_table (a := 7) (D := 7) (b := 14) (K := 2) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) k
  simpa only [narrowSevenRowDimerRawMoment, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, show 7 * 2 = 14 by decide, show 7 * 14 = 98 by decide, Nat.cast_ofNat] using h

#print axioms narrowSevenRowVerifiedRawMoment_eq
#print axioms narrowSevenRowRawCertificate_evaluation
#print axioms narrowSevenRowRawCertificate_eq_moment

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
