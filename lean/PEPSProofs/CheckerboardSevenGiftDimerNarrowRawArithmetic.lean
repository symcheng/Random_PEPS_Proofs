import PEPSProofs.CheckerboardSevenGiftDimerNarrowRawTable
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificateSound

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

/-- The numerical Bell table with verified spectral lookup values. -/
noncomputable def narrowSingleGiftDimerCertifiedBellTable (k : ℕ) : ℚ :=
  ((singleGiftDimerBellCertificateRows k).map fun r ↦ r.2 * narrowSingleGiftDimerCertifiedTraceProduct r.1).sum

theorem narrowSingleGiftDimerCertifiedBellTable_eq (k : ℕ) (hk : k ≤ 16) :
    narrowSingleGiftDimerCertifiedBellTable k = dimerFastCachedBellTable 49 7 14 2 7 k := by
  change ((singleGiftDimerBellCertificateRows k).map
    (fun r ↦ r.2 * narrowSingleGiftDimerCertifiedTraceProduct r.1)).sum =
    ((dimerFastBellRows 49 k).map (fun r ↦ r.2 *
      (dimerCachedTraceTable 7 14 r.1 * dimerCachedTraceTable 2 7 r.1))).sum
  simp only [narrowSingleGiftDimerCertifiedTraceProduct_eq, ← singleGiftDimerBellCertificateRows_eq k hk]

#print axioms narrowSingleGiftDimerCertifiedBellTable_eq

/-- The scaled Bell sum evaluated using the certified finite trace table. -/
noncomputable def narrowSingleGiftDimerVerifiedRawMoment (k : ℕ) : ℚ :=
  (14 : ℚ) ^ k * k.factorial / ((686 : ℕ).ascFactorial k : ℚ) *
    narrowSingleGiftDimerCertifiedBellTable k

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
