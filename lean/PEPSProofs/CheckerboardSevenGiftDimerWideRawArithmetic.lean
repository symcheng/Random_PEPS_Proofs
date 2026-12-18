import PEPSProofs.CheckerboardSevenGiftDimerWideRawTable
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateSound

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- The numerical Bell table with verified spectral lookup values. -/
noncomputable def wideSingleGiftDimerCertifiedBellTable (k : ℕ) : ℚ :=
  ((singleGiftDimerBellCertificateRows k).map fun r ↦ r.2 * wideSingleGiftDimerCertifiedTraceProduct r.1).sum

theorem wideSingleGiftDimerCertifiedBellTable_eq (k : ℕ) (hk : k ≤ 16) :
    wideSingleGiftDimerCertifiedBellTable k = dimerFastCachedBellTable 49 7 686 2 7 k := by
  change ((singleGiftDimerBellCertificateRows k).map
    (fun r ↦ r.2 * wideSingleGiftDimerCertifiedTraceProduct r.1)).sum =
    ((dimerFastBellRows 49 k).map (fun r ↦ r.2 *
      (dimerCachedTraceTable 7 686 r.1 * dimerCachedTraceTable 2 7 r.1))).sum
  simp only [wideSingleGiftDimerCertifiedTraceProduct_eq, ← singleGiftDimerBellCertificateRows_eq k hk]

#print axioms wideSingleGiftDimerCertifiedBellTable_eq

/-- The scaled Bell sum evaluated using the certified finite trace table. -/
noncomputable def wideSingleGiftDimerVerifiedRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((686 : ℕ).ascFactorial k : ℚ) *
    wideSingleGiftDimerCertifiedBellTable k

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
