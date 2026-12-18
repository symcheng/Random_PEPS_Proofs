import PEPSProofs.CheckerboardSixDimerTable
import PEPSProofs.CheckerboardSevenGiftDimerAverageBellCertificate

/-! The one-gift six-row angular law is the existing spectral dimer
law with its three independent draws permuted. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenGiftCertificate

theorem sixDimer_one_law (b : ℕ) :
    sixDimerShiftLaw b 1 1 =
      (dimerSpectralLaw 6 6 b 2 6).map dimerSpectralAngle := by
  let ν := law (Fin 6 × Fin 2)
  let μ := law (Fin b × Fin 6)
  let ρ := law (Fin 6 × (Fin 6 × Fin 2))
  let S (z : SixDimerGift × Sample (Fin b × Fin 6) × Sample (Fin 6 × (Fin 6 × Fin 2))) :=
    ((z.2.1, z.1), z.2.2)
  have hs : MeasurePreserving S (ν.prod (μ.prod ρ)) (dimerSpectralLaw 6 6 b 2 6) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc ν μ ρ).symm MeasurableEquiv.prodAssoc)
  rw [← hs.map_eq, Measure.map_map measurable_dimerSpectralAngle hs.measurable]
  change (ν.prod (μ.prod ρ)).map (fun z ↦ dimerSpectralAngle (S z) / ((1 : ℚ) : ℝ)) = _
  simp only [Rat.cast_one, div_one, Function.comp_def]

def sixDimerOneMomentQ (b k : ℕ) : ℚ :=
  (12 : ℚ) ^ k * k.factorial / ((72 : ℕ).ascFactorial k : ℚ) *
    dimerFastCachedBellTable 6 6 b 2 6 k

/-- The exact rational Bell sum computes the nonnegative integral.
The maximum with zero is the real projection of ENNReal.ofReal. -/
theorem sixDimer_one_raw {b : ℕ} (hb : 6 ≤ b) (k : ℕ) :
    (∫ t, t ^ k ∂sixDimerShiftLaw b 1 1) = (max (sixDimerOneMomentQ b k) 0 : ℚ) := by
  have hn : 0 ≤ᵐ[sixDimerShiftLaw b 1 1] (fun t : ℝ ↦ t ^ k) :=
    (sixDimerShiftLaw_support (by omega : 0 < b) 1 le_rfl 1).mono fun _ ht ↦ pow_nonneg ht.1.le _
  have hf : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ k)) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae hn (by fun_prop), sixDimer_one_law,
    lintegral_map hf measurable_dimerSpectralAngle, dimerSpectralAngle_nat_lintegral_eq_table
      (by decide) (by decide) hb (by decide) (by decide) k, ENNReal.toReal_ofReal']
  rw [sixDimerOneMomentQ, dimerFastCachedBellTable_eq (by decide) hb (by decide) (by decide)]
  simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat, Nat.cast_ofNat, show 6 * 2 = 12 by decide, show 6 * 12 = 72 by decide]

/-- Change the existing 49-row Bell weights to six rows. Each missing
fixed point and each retained cycle contributes one factor of 6/49. -/
def sixDimerBellRows (k : ℕ) : List (List ℕ × ℚ) :=
  (singleGiftDimerBellCertificateRows k).map fun r ↦
    (r.1, r.2 * ((6 : ℚ) / 49) ^ (k - r.1.sum + r.1.length))

set_option maxHeartbeats 18000000 in
set_option cbv.maxSteps 40000000 in
private theorem sixDimerBellStep (k : ℕ) (hk : k < 11) :
    dimerFastBellStep 6 k sixDimerBellRows = sixDimerBellRows (k + 1) := by
  interval_cases k <;> decide_cbv

theorem sixDimerBellRows_eq (k : ℕ) (hk : k ≤ 11) :
    dimerFastBellRows 6 k = sixDimerBellRows k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [dimerFastBellRows]; decide +kernel
    | succ k =>
      rw [dimerFastBellRows_eq_step_of 6 k sixDimerBellRows]
      · exact sixDimerBellStep k (by omega)
      · intro j hj
        exact ih j (by omega) (by omega)

private def sixDimerOneLowQ (b k : ℕ) : ℚ :=
  (12 : ℚ) ^ k * k.factorial / ((72 : ℕ).ascFactorial k : ℚ) *
    ((sixDimerBellRows k).map fun r ↦ r.2 *
      (dimerCachedTraceTable 6 b r.1 * dimerCachedTraceTable 2 6 r.1)).sum

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem sixDimer_one_low_check : ∀ (p : Fin 2) (j : Fin 3) (k : Fin 9),
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    max (sixDimerOneLowQ b k.val) 0 = (sixDimerRow p j 1).raw k.val := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem sixDimer_one_check_3 : ∀ (j i : Fin 3),
    let b := 3 * 6 ^ (j.val + 1)
    let k := i.val + 9
    max (sixDimerOneLowQ b k) 0 = (sixDimerRow 0 j 1).raw k := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem sixDimer_one_check_4 : ∀ (j i : Fin 3),
    let b := 4 * 6 ^ (j.val + 1)
    let k := i.val + 9
    max (sixDimerOneLowQ b k) 0 = (sixDimerRow 1 j 1).raw k := by
  decide +kernel

/-- The ordinary moments needed for the polynomial have been checked.
Only the higher orders in the remainder still require arithmetic. -/
theorem sixDimer_one_polynomial (p : Fin 2) (j : Fin 3) (k : ℕ) (hk : k < 12) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    max (sixDimerOneMomentQ b k) 0 = (sixDimerRow p j 1).raw k := by
  intro b
  rw [sixDimerOneMomentQ, dimerFastCachedBellTable, sixDimerBellRows_eq k (by omega)]
  change max (sixDimerOneLowQ b k) 0 = _
  by_cases h : k < 9
  · exact sixDimer_one_low_check p j ⟨k, h⟩
  let i : Fin 3 := ⟨k - 9, by omega⟩
  rw [show k = i.val + 9 by dsimp [i]; omega]
  unfold b
  fin_cases p
  · exact sixDimer_one_check_3 j i
  · exact sixDimer_one_check_4 j i

/-- The six one-donation angular targets reduce to finite rational
comparisons at orders 12 through 24. -/
theorem sixDimer_one_angle_of_high (p : Fin 2) (j : Fin 3) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let row := sixDimerRow p j 1
    (∀ k : ℕ, 12 ≤ k → k ≤ 24 → max (sixDimerOneMomentQ b k) 0 = row.raw k) →
    (∫⁻ t, ENNReal.ofReal (t ^ (-(8 / 3 : ℝ))) ∂sixDimerShiftLaw b 1 1) ≤
      ENNReal.ofReal (row.target : ℝ) := by
  intro b row high
  have hb : 6 ≤ b := by
    have h : 3 * 6 ^ 1 ≤ b :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  apply sixDimerAngle_of_raw p j 1
  intro k _ hk
  rw [sixDimer_one_raw hb]
  apply congrArg (fun q : ℚ ↦ (q : ℝ))
  rcases lt_or_ge k 12 with h | h
  · exact sixDimer_one_polynomial p j k h
  · exact high k h hk

end PEPSProofs.ReadoutBorn
