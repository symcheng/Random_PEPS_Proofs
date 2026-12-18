import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificate
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorSpectrum

/-! Only degrees zero through six are needed for a traced black recipient.
Both certificates are proved against the original Gaussian angle laws. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer

def oneRaw : ℕ → ℚ
  | 0 => mkRat 1 1
  | 1 => mkRat 1 1
  | 2 => mkRat 10878 10835
  | 3 => mkRat 5427436 5363325
  | 4 => mkRat 1876639405816 1832556975975
  | 5 => mkRat 32412950401496 31153468591575
  | 6 => mkRat 1445051742139630576 1361603882752907475
  | _ => 0

def twoRaw : ℕ → ℚ
  | 0 => mkRat 1 1
  | 1 => mkRat 1 1
  | 2 => mkRat 108388 108075
  | 3 => mkRat 107382128 106453875
  | 4 => mkRat 1248893337290816 1227376452163125
  | 5 => mkRat 425288848431157312 413134913798107875
  | 6 => mkRat 707774207471212001195264 677617045933639212344625
  | _ => 0

/-- A key omits its fixed points. Each cycle now has weight 14 instead of 49. -/
def rows (k : ℕ) : List (List ℕ × ℚ) :=
  (singleGiftDimerBellCertificateRows k).map fun r ↦
    (r.1, r.2 * ((2 : ℚ)/7) ^ (k - r.1.sum + r.1.length))

theorem rows_eq (k : ℕ) (hk : k ≤ 6) : dimerFastBellRows 14 k = rows k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [dimerFastBellRows]; decide +kernel
    | succ k =>
      rw [dimerFastBellRows_eq_step_of 14 k rows, ← dimerKernelBellStep_eq]
      · have hk' : k < 6 := by omega
        interval_cases k <;> decide +kernel
      · exact fun j hj ↦ ih j (by omega) (by omega)

set_option maxRecDepth 4096 in
theorem one_raw_eval (k : ℕ) (hk : k ≤ 6) :
    oneRaw k = (14 : ℚ) ^ k * k.factorial / ((196 : ℕ).ascFactorial k : ℚ) *
      dimerFastCachedBellTable 14 7 14 2 7 k := by
  unfold dimerFastCachedBellTable
  rw [rows_eq k hk]
  interval_cases k <;> decide +kernel

theorem one_moment (k : ℕ) (hk : k ≤ 6) :
    (∫⁻ z, ENNReal.ofReal (dimerSpectralAngle z ^ k) ∂dimerSpectralLaw 14 7 14 2 7) =
      ENNReal.ofReal (oneRaw k : ℝ) := by
  rw [one_raw_eval k hk, dimerFastCachedBellTable_eq (by decide) (by decide) (by decide) (by decide)]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    show 7 * 2 = 14 by decide, show 14 * 14 = 196 by decide, Nat.cast_ofNat] using
    dimerSpectralAngle_nat_lintegral_eq_table (by decide : 0 < 14) (by decide : 0 < 7)
      (by decide : 7 ≤ 14) (by decide : 0 < 2) (by decide : 2 ≤ 7) k

def pairTable (k : ℕ) : ℚ :=
  ((rows k).map fun r ↦ r.2 * (dimerCachedTraceTable 7 14 r.1 *
    dimerCachedTraceTable 2 7 r.1 * dimerCachedTraceTable 2 7 r.1)).sum

theorem pairTable_eq (k : ℕ) (hk : k ≤ 6) :
    pairTable k = twoDonorDimerAveragedBellTable 14 14 k := by
  unfold pairTable twoDonorDimerAveragedBellTable
  let F (key : List ℕ) := dimerCachedTraceTable 7 14 key *
    dimerCachedTraceTable 2 7 key * dimerCachedTraceTable 2 7 key
  have h : ((dimerFastBellRows 14 k).map (fun r ↦ r.2 * F r.1)).sum =
      ((dimerBellCycleRows 14 k).map (fun r ↦ r.2 * F (dimerReducedCycleKey r.1))).sum :=
    dimerFastBellRows_eval 14 k F
  change ((rows k).map fun r ↦ r.2 * F r.1).sum = _
  rw [← rows_eq k hk, h]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hp := (dimerBellCycleRows_valid 14 k r hr).2
  unfold F
  rw [dimerCachedTraceTable_eq, dimerCachedTraceTable_eq,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 7) (by decide : 7 ≤ 14) r.1 hp,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 2) (by decide : 2 ≤ 7) r.1 hp]
  ring

set_option maxRecDepth 4096 in
theorem two_raw_eval (k : ℕ) (hk : k ≤ 6) :
    twoRaw k = (28 : ℚ) ^ k * k.factorial / ((392 : ℕ).ascFactorial k : ℚ) * pairTable k := by
  interval_cases k <;> decide +kernel

theorem two_moment (k : ℕ) (hk : k ≤ 6) :
    (∫⁻ z, ENNReal.ofReal (twoDonorDimerSpectralAngle z ^ k) ∂twoDonorDimerLaw 14 14) =
      ENNReal.ofReal (twoRaw k : ℝ) := by
  rw [two_raw_eval k hk, pairTable_eq k hk]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    show 14 * 28 = 392 by decide, Nat.cast_ofNat] using
    twoDonorDimerSpectralAngle_nat_lintegral_eq_table (by decide : 0 < 14) (by decide : 7 ≤ 14) k

end PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer
