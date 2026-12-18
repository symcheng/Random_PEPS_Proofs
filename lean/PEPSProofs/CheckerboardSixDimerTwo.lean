import PEPSProofs.CheckerboardSixDimerOne
import PEPSProofs.CheckerboardSevenGiftDimerTwoDonorSpectrum

/-! The two independent binary gifts contribute two copies of the
same trace moment at each cycle key, before summing the Bell rows. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal Kronecker

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

def sixDimerTwoTraceQ (b : ℕ) (key : List ℕ) : ℚ :=
  dimerCachedTraceTable 6 b key * dimerCachedTraceTable 2 6 key ^ 2

def sixDimerTwoMomentQ (b k : ℕ) : ℚ :=
  (24 : ℚ) ^ k * k.factorial / ((144 : ℕ).ascFactorial k : ℚ) *
    ((dimerFastBellRows 6 k).map (fun r ↦ r.2 * sixDimerTwoTraceQ b r.1)).sum

theorem sixDimerTwoMomentQ_eq {b : ℕ} (hb : 6 ≤ b) (k : ℕ) :
    sixDimerTwoMomentQ b k =
      (24 : ℚ) ^ k * k.factorial / ((144 : ℕ).ascFactorial k : ℚ) *
        twoDonorDimerAveragedBellTable 6 b k 6 := by
  have hBell : ((dimerFastBellRows 6 k).map (fun r ↦ r.2 * sixDimerTwoTraceQ b r.1)).sum =
      ((dimerBellCycleRows 6 k).map (fun r ↦ r.2 * sixDimerTwoTraceQ b (dimerReducedCycleKey r.1))).sum :=
    dimerFastBellRows_eval 6 k (sixDimerTwoTraceQ b)
  rw [sixDimerTwoMomentQ, hBell]
  congr 1
  unfold twoDonorDimerAveragedBellTable
  congr 1
  apply List.map_congr_left
  intro r hr
  have hp := (dimerBellCycleRows_valid 6 k r hr).2
  rw [sixDimerTwoTraceQ, dimerCachedTraceTable_eq, dimerCachedTraceTable_eq,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 6) hb r.1 hp,
    dimerWishartTraceTable_reduced_eq (by decide : 0 < 2) (by decide : 2 ≤ 6) r.1 hp]
  ring

/-- Compute ordinary moments under the actual product of the four
Gaussian draws in the two-gift angular law. -/
theorem sixDimer_two_moment {b : ℕ} (hb : 6 ≤ b) (k : ℕ) :
    (∫⁻ t, ENNReal.ofReal (t ^ k) ∂sixDimerShiftLaw b 1 2) =
      ENNReal.ofReal (sixDimerTwoMomentQ b k : ℝ) := by
  let W : ℝ := 24 ^ k * (k.factorial : ℝ) / ((144 : ℕ).ascFactorial k : ℝ)
  have hW : 0 ≤ W := by unfold W; positivity
  have hFactor (y : SixDimerGift × SixDimerGift) (w : Sample (Fin b × Fin 6)) :
      (∫⁻ x, ENNReal.ofReal (recipientAngle (normalizedGaussianWishart w ⊗ₖ sixDimerGiftPair y) x ^ k)
        ∂law (Fin 6 × (Fin 6 × Fin 4))) =
        ENNReal.ofReal (W * pairedDimerBellValue 6 k (w, y)) := by
    simpa only [Nat.reduceMul, Nat.cast_ofNat] using!
      (pairedDimerRecipient_lintegral (D := 6) (a := 6) (b := b) (by decide) (by decide) k (w, y))
  have hi := (integral_pairedDimerBellValue (a := 6) (by decide : 2 ≤ 6) hb k).1
  rw [sixDimer_two_integral b _ (by fun_prop)]
  simp_rw [hFactor]
  rw [← lintegral_prod_symm (fun z ↦ ENNReal.ofReal (W * pairedDimerBellValue 6 k z))
    (hi.const_mul W).aemeasurable.ennreal_ofReal]
  rw [pairedDimerBellValue_lintegral (by decide) (by decide) hb k W hW, sixDimerTwoMomentQ_eq hb]
  simp only [W, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

theorem sixDimer_two_raw {b : ℕ} (hb : 6 ≤ b) (k : ℕ) :
    (∫ t, t ^ k ∂sixDimerShiftLaw b 1 2) = (max (sixDimerTwoMomentQ b k) 0 : ℚ) := by
  have hn : 0 ≤ᵐ[sixDimerShiftLaw b 1 2] (fun t : ℝ ↦ t ^ k) :=
    (sixDimerShiftLaw_support (by omega : 0 < b) 1 le_rfl 2).mono fun _ ht ↦ pow_nonneg ht.1.le _
  rw [integral_eq_lintegral_of_nonneg_ae hn (by fun_prop), sixDimer_two_moment hb,
    ENNReal.toReal_ofReal', Rat.cast_max, Rat.cast_zero]

private def sixDimerTwoLowQ (b k : ℕ) : ℚ :=
  (24 : ℚ) ^ k * k.factorial / ((144 : ℕ).ascFactorial k : ℚ) *
    ((sixDimerBellRows k).map (fun r ↦ r.2 * sixDimerTwoTraceQ b r.1)).sum

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem sixDimer_two_low_check : ∀ (p : Fin 2) (j : Fin 3) (k : Fin 9),
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    max (sixDimerTwoLowQ b k.val) 0 = (sixDimerRow p j 2).raw k.val := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem sixDimer_two_check_3 : ∀ (j i : Fin 3),
    let b := 3 * 6 ^ (j.val + 1)
    let k := i.val + 9
    max (sixDimerTwoLowQ b k) 0 = (sixDimerRow 0 j 2).raw k := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem sixDimer_two_check_4 : ∀ (j i : Fin 3),
    let b := 4 * 6 ^ (j.val + 1)
    let k := i.val + 9
    max (sixDimerTwoLowQ b k) 0 = (sixDimerRow 1 j 2).raw k := by
  decide +kernel

/-- The ordinary moments needed for the polynomial have been checked.
Only the higher orders in the remainder still require arithmetic. -/
theorem sixDimer_two_polynomial (p : Fin 2) (j : Fin 3) (k : ℕ) (hk : k < 12) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    max (sixDimerTwoMomentQ b k) 0 = (sixDimerRow p j 2).raw k := by
  intro b
  rw [sixDimerTwoMomentQ, sixDimerBellRows_eq k (by omega)]
  change max (sixDimerTwoLowQ b k) 0 = _
  by_cases h : k < 9
  · exact sixDimer_two_low_check p j ⟨k, h⟩
  let i : Fin 3 := ⟨k - 9, by omega⟩
  rw [show k = i.val + 9 by dsimp [i]; omega]
  unfold b
  fin_cases p
  · exact sixDimer_two_check_3 j i
  · exact sixDimer_two_check_4 j i

/-- The six two-donation angular targets reduce to finite rational
comparisons at orders 12 through 24. -/
theorem sixDimer_two_angle_of_high (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let row := sixDimerRow p j 2
    (∀ k : ℕ, 12 ≤ k → k ≤ 24 → max (sixDimerTwoMomentQ b k) 0 = row.raw k) →
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 2) ≤
      ENNReal.ofReal (row.target : ℝ) := by
  intro b row high
  have hb : 6 ≤ b := by
    have h : 3 * 6 ^ 1 ≤ b :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  apply sixDimerAngle_of_raw p j 2
  intro k _ hk
  rw [sixDimer_two_raw hb]
  apply congrArg (fun q : ℚ ↦ (q : ℝ))
  rcases lt_or_ge k 12 with h | h
  · exact sixDimer_two_polynomial p j k h
  · exact high k h hk

end PEPSProofs.ReadoutBorn
