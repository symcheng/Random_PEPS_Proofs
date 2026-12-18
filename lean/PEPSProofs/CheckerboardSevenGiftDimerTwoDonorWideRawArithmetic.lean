import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorWideRawTable
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBell
import PEPSProofs.CheckerboardSevenGiftDimerWideTrace

/-! The exact Bell computation reuses the existing 686-column cache
and includes an additional copy of the normalized donor traces. -/

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def twoDonorWideVerifiedRawMoment (k : ℕ) : ℚ :=
  (28 : ℚ) ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℚ) *
    ((smallRecipientBellRows k).map fun r ↦ r.2 *
      (wideSingleGiftDimerCertifiedTraceProduct r.1 * dimerCachedTraceTable 2 7 r.1)).sum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem twoDonorWideRawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    twoDonorWideRawCertificate k = twoDonorWideVerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

#print axioms twoDonorWideRawCertificate_evaluation

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
