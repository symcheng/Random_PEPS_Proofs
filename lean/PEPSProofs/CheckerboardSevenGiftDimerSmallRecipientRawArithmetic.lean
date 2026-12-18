import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBell
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientRawTable
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace

/-! The seven-row moment certificate reuses the same 686-column
spectral cache. Only the Bell coefficient attached to each key and
the retained recipient's Gamma normalization change. -/

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

def smallRecipientDimerRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((98 : ℕ).ascFactorial k : ℚ) * dimerAveragedBellTable 7 7 686 2 7 k

/-- The finite arithmetic uses the previously verified spectra of the
white array and the rank-two donor. -/
noncomputable def smallRecipientVerifiedRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((98 : ℕ).ascFactorial k : ℚ) *
    ((smallRecipientBellRows k).map fun r ↦ r.2 * wideSingleGiftDimerCertifiedTraceProduct r.1).sum

theorem smallRecipientVerifiedRawMoment_eq (k : ℕ) (hk : k ≤ 16) :
    smallRecipientVerifiedRawMoment k = smallRecipientDimerRawMoment k := by
  have hBell :
      ((smallRecipientBellRows k).map fun r ↦ r.2 * wideSingleGiftDimerCertifiedTraceProduct r.1).sum =
        dimerFastCachedBellTable 7 7 686 2 7 k := by
    change ((smallRecipientBellRows k).map (fun r ↦ r.2 * wideSingleGiftDimerCertifiedTraceProduct r.1)).sum =
      ((dimerFastBellRows 7 k).map (fun r ↦ r.2 *
        (dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1))).sum
    simp only [wideSingleGiftDimerCertifiedTraceProduct_eq, ← smallRecipientBellRows_eq k hk]
  simp only [smallRecipientVerifiedRawMoment, smallRecipientDimerRawMoment, hBell,
    dimerFastCachedBellTable_eq (D := 7) (b := 686) (K := 2) (c := 7)
      (by decide) (by decide) (by decide) (by decide)]

#print axioms smallRecipientVerifiedRawMoment_eq

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
