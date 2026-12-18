import PEPSProofs.CheckerboardSevenGiftDimerTwoDonor98RawTable
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBell
import PEPSProofs.CheckerboardSevenGiftDimerAverageExactTrace
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorSpectrum

/-! The exact Bell computation reuses the existing 98-column cache
and includes an additional copy of the normalized donor traces. -/

open MeasureTheory
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def twoDonor98VerifiedRawMoment (k : ℕ) : ℚ :=
  (28 : ℚ) ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℚ) *
    ((smallRecipientBellRows k).map fun r ↦ r.2 *
      (singleGiftDimerCertifiedTraceProduct r.1 * dimerCachedTraceTable 2 7 r.1)).sum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem twoDonor98RawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    twoDonor98RawCertificate k = twoDonor98VerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

private theorem twoDonor98VerifiedRawMoment_eq (k : ℕ) (hk : k ≤ 16) :
    twoDonor98VerifiedRawMoment k =
      (28 : ℚ) ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℚ) *
        twoDonorDimerAveragedBellTable 7 98 k := by
  let F (key : List ℕ) := dimerCachedTraceTable 7 98 key * dimerCachedTraceTable 2 7 key *
    dimerCachedTraceTable 2 7 key
  have hBell : ((dimerFastBellRows 7 k).map (fun r ↦ r.2 * F r.1)).sum =
      ((dimerBellCycleRows 7 k).map (fun r ↦ r.2 * F (dimerReducedCycleKey r.1))).sum :=
    dimerFastBellRows_eval 7 k F
  unfold twoDonor98VerifiedRawMoment
  simp_rw [← smallRecipientBellRows_eq k hk, singleGiftDimerCertifiedTraceProduct_eq]
  change _ * ((dimerFastBellRows 7 k).map (fun r ↦ r.2 * F r.1)).sum = _
  rw [hBell]
  congr 1
  unfold twoDonorDimerAveragedBellTable
  congr 1
  apply List.map_congr_left
  intro r hr
  have hp := (dimerBellCycleRows_valid 7 k r hr).2
  unfold F
  rw [dimerCachedTraceTable_eq, dimerCachedTraceTable_eq,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 7) (by decide : 7 ≤ 98) r.1 hp,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 2) (by decide : 2 ≤ 7) r.1 hp]
  ring

/-- The values used in the numerical comparison are the exact
moments of the original compressed two-donor Gaussian angle. -/
theorem twoDonor98RawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    (∫⁻ z : TwoDonorDimerDraw 7 98, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ k)
      ∂twoDonorDimerLaw 7 98) = ENNReal.ofReal (twoDonor98RawCertificate k : ℝ) := by
  rw [twoDonor98RawCertificate_evaluation k hk, twoDonor98VerifiedRawMoment_eq k hk]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    show 7 * 28 = 196 by decide, Nat.cast_ofNat] using
    twoDonorDimerSpectralAngle_nat_lintegral_eq_table (by decide : 0 < 7) (by decide : 7 ≤ 98) k

#print axioms twoDonor98RawCertificate_evaluation
#print axioms twoDonor98RawCertificate_eq_moment

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
