import PEPSProofs.CheckerboardSevenGiftDimerAverageRawCertificate
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateSound

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- The numerical Bell table with verified spectral lookup values. -/
def singleGiftDimerCertifiedBellTable (k : ℕ) : ℚ :=
  ((singleGiftDimerBellCertificateRows k).map fun r ↦ r.2 * singleGiftDimerCertifiedTraceProduct r.1).sum

theorem singleGiftDimerCertifiedBellTable_eq (k : ℕ) (hk : k ≤ 16) :
    singleGiftDimerCertifiedBellTable k = dimerFastCachedBellTable 49 7 98 2 7 k := by
  change ((singleGiftDimerBellCertificateRows k).map
    (fun r ↦ r.2 * singleGiftDimerCertifiedTraceProduct r.1)).sum =
    ((dimerFastBellRows 49 k).map (fun r ↦ r.2 *
      (dimerCachedTraceTable 7 98 r.1 * dimerCachedTraceTable 2 7 r.1))).sum
  simp only [singleGiftDimerCertifiedTraceProduct_eq, ← singleGiftDimerBellCertificateRows_eq k hk]

#print axioms singleGiftDimerCertifiedBellTable_eq

/-- The scaled Bell sum evaluated using the certified finite trace table. -/
def singleGiftDimerVerifiedRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((686 : ℕ).ascFactorial k : ℚ) *
    singleGiftDimerCertifiedBellTable k

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
