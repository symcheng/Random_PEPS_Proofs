import PEPSProofs.CheckerboardSevenGiftDimerTwoDonor14RawTable
import PEPSProofs.CheckerboardSevenGiftDimerSmallRecipientBell
import PEPSProofs.CheckerboardSevenGiftDimerNarrowTrace
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorSpectrum

/-! The exact Bell computation reuses the existing 14-column cache
and includes an additional copy of the normalized donor traces. -/

open MeasureTheory
open scoped ENNReal

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate

noncomputable def twoDonor14VerifiedRawMoment (k : ℕ) : ℚ :=
  (28 : ℚ) ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℚ) *
    ((smallRecipientBellRows k).map fun r ↦ r.2 *
      (narrowSingleGiftDimerCertifiedTraceProduct r.1 * dimerCachedTraceTable 2 7 r.1)).sum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem twoDonor14RawCertificate_evaluation (k : ℕ) (hk : k ≤ 16) :
    twoDonor14RawCertificate k = twoDonor14VerifiedRawMoment k := by
  interval_cases k <;> decide +kernel

private theorem twoDonor14VerifiedRawMoment_eq (k : ℕ) (hk : k ≤ 16) :
    twoDonor14VerifiedRawMoment k =
      (28 : ℚ) ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℚ) *
        twoDonorDimerAveragedBellTable 7 14 k := by
  let F (key : List ℕ) := dimerCachedTraceTable 7 14 key * dimerCachedTraceTable 2 7 key *
    dimerCachedTraceTable 2 7 key
  have hBell : ((dimerFastBellRows 7 k).map (fun r ↦ r.2 * F r.1)).sum =
      ((dimerBellCycleRows 7 k).map (fun r ↦ r.2 * F (dimerReducedCycleKey r.1))).sum :=
    dimerFastBellRows_eval 7 k F
  unfold twoDonor14VerifiedRawMoment
  simp_rw [← smallRecipientBellRows_eq k hk, narrowSingleGiftDimerCertifiedTraceProduct_eq]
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
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 7) (by decide : 7 ≤ 14) r.1 hp,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 2) (by decide : 2 ≤ 7) r.1 hp]
  ring

/-- The values used in the numerical comparison are the exact
moments of the original compressed two-donor Gaussian angle. -/
theorem twoDonor14RawCertificate_eq_moment (k : ℕ) (hk : k ≤ 16) :
    (∫⁻ z : TwoDonorDimerDraw 7 14, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ k)
      ∂twoDonorDimerLaw 7 14) = ENNReal.ofReal (twoDonor14RawCertificate k : ℝ) := by
  rw [twoDonor14RawCertificate_evaluation k hk, twoDonor14VerifiedRawMoment_eq k hk]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    show 7 * 28 = 196 by decide, Nat.cast_ofNat] using
    twoDonorDimerSpectralAngle_nat_lintegral_eq_table (by decide : 0 < 7) (by decide : 7 ≤ 14) k

#print axioms twoDonor14RawCertificate_evaluation
#print axioms twoDonor14RawCertificate_eq_moment

end PEPSProofs.ReadoutBorn.SevenGiftCertificate
