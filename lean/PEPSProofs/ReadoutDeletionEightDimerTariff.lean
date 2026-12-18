import PEPSProofs.ReadoutDeletionEightDimerAnalytic
import PEPSProofs.ReadoutDeletionNearHalfSingleMoments

/-! Native six-dimensional dimer charge for adjacent deletions. -/

open MeasureTheory Matrix QICLean.ComplexGaussian
open scoped ENNReal BigOperators Matrix ComplexConjugate

noncomputable section

namespace PEPSProofs.ReadoutBorn.EightDimerCertificate

private abbrev DimerSample (a b : ℕ) := Sample (Fin a × Fin 6) × Sample (Fin b × Fin 6)
private abbrev dimerLaw (a b : ℕ) : Measure (DimerSample a b) :=
  (law (Fin a × Fin 6)).prod (law (Fin b × Fin 6))

private theorem measurable_gaussianDimerFrobenius (a b : ℕ) :
    Measurable (fun z : DimerSample a b ↦ gaussianDimerFrobenius z.1 z.2) := by
  change Measurable (fun z : DimerSample a b ↦
    (∑ i : Fin a, ∑ j : Fin b, Complex.normSq
      (∑ k : Fin 6, conj (coordinate (i, k) z.1) * coordinate (j, k) z.2)) /
        ((a : ℝ) * (b : ℝ) * (Fintype.card (Fin 6) : ℝ)))
  simp_rw [coordinate_apply]
  fun_prop

/-- The per-dimer charge for i and j closed legs. -/
def dimerTariff (i j : ℕ) : ℚ :=
  ((5273 / 5000 : ℚ) ^ 2) / (41 / 40) ^ (i + j - 3) * (41 / 40) ^ (3 - (i + j))

/-- For the native Gaussian product with the six sorted closed-leg
pairs, the inverse (8/3) moment at Hölder weight (3/4) is bounded
by the exact rational dimer tariff. -/
theorem inverseFrobenius_core_tariff {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 3) :
    (∫⁻ z : DimerSample (2 * 6 ^ i) (2 * 6 ^ j),
        ENNReal.ofReal (gaussianDimerFrobenius z.1 z.2 ^ (-(8 / 3) : ℝ))
      ∂dimerLaw (2 * 6 ^ i) (2 * 6 ^ j)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal (dimerTariff i j : ℝ) := by
  let a := 2 * 6 ^ i
  let b := 2 * 6 ^ j
  let R₂ : ℝ := pairUpper a b 2
  let R₃ : ℝ := pairUpper a b 3
  let C : ℝ := dimerTariff i j
  let f (z : DimerSample a b) := gaussianDimerFrobenius z.1 z.2
  have ha : 6 ≤ a := by
    have hpow : 6 ≤ 6 ^ i := by simpa using Nat.pow_le_pow_right (by decide : 0 < (6 : ℕ)) hi
    unfold a
    omega
  have hb : 6 < b := by
    have hpow : 6 ≤ 6 ^ j := by simpa using Nat.pow_le_pow_right (by decide : 0 < (6 : ℕ)) (hi.trans hij)
    unfold b
    omega
  have h₂ : (∫⁻ z, ENNReal.ofReal (f z ^ (-2 : ℝ)) ∂dimerLaw a b) ≤ ENNReal.ofReal R₂ := by
    simpa only [Nat.cast_ofNat] using inverseFrobenius_le_pairUpper ha hb 2 (Or.inl rfl)
  have h₃ : (∫⁻ z, ENNReal.ofReal (f z ^ (-3 : ℝ)) ∂dimerLaw a b) ≤ ENNReal.ofReal R₃ := by
    simpa only [Nat.cast_ofNat] using inverseFrobenius_le_pairUpper ha hb 3 (Or.inr rfl)
  have hF : Measurable f := measurable_gaussianDimerFrobenius a b
  have hNN : ∀ᵐ z ∂dimerLaw a b, 0 ≤ f z := ae_of_all _ fun z ↦ by
    dsimp only [f, gaussianDimerFrobenius]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _) (by positivity)
  have hInterp := readout_inverse_core_interpolation (dimerLaw a b) f hF _ _ h₂ h₃ hNN
  have hNum : R₂ * R₃ ^ 2 ≤ C ^ 4 := by
    have hR := (Rat.cast_lt (K := ℝ)).mpr (tariff_certified i j hi hij hj)
    simpa only [interpolatedFourth, tariffFourth, dimerTariff, R₂, R₃, C, a, b,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_div] using hR.le
  have hR₂ : 0 ≤ R₂ := by exact pairUpper_nonneg ha hb 2 (Or.inl rfl)
  have hR₃ : 0 ≤ R₃ := by exact pairUpper_nonneg ha hb 3 (Or.inr rfl)
  have hC : 0 ≤ C := by
    simp only [C, dimerTariff, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
    positivity
  change (∫⁻ z, ENNReal.ofReal (f z ^ (-(8 / 3) : ℝ)) ∂dimerLaw a b) ^ (3 / 4 : ℝ) ≤ ENNReal.ofReal C
  refine (ENNReal.rpow_le_rpow hInterp (by norm_num)).trans ?_
  calc
    _ = (ENNReal.ofReal (R₂ * R₃ ^ 2)) ^ (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_mul hR₂, ENNReal.ofReal_pow hR₃, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (ENNReal.ofReal (C ^ 4)) ^ (1 / 4 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hNum) (by norm_num)
    _ = ENNReal.ofReal C := by
      rw [ENNReal.ofReal_pow hC, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (↑(4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one]

end PEPSProofs.ReadoutBorn.EightDimerCertificate
