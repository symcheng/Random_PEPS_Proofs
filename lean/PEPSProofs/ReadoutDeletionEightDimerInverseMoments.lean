import PEPSProofs.ReadoutDeletionEightDimerCentral

/-! Rational inverse angular and radial moments used in the dimer
certificate. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.EightDimerCertificate

private abbrev DimerSample (a b : ℕ) := Sample (Fin a × Fin 6) × Sample (Fin b × Fin 6)
private abbrev dimerLaw (a b : ℕ) : Measure (DimerSample a b) :=
  (law (Fin a × Fin 6)).prod (law (Fin b × Fin 6))

private theorem falling_eq_descFactorial (p m : ℕ) : falling p m = p.descFactorial m := by
  rw [falling, Nat.descFactorial_eq_prod_range, ← List.toFinset_range,
    List.prod_toFinset (fun i ↦ p - i) List.nodup_range]

private theorem gamma_ratio_eq_falling {p m : ℕ} (hp : m < p) :
    Real.Gamma (p : ℝ) / Real.Gamma ((p : ℝ) - m) = (falling (p - 1) m : ℝ) := by
  have hp' : p = (p - 1) + 1 := by omega
  have hm : p - m = (p - 1 - m) + 1 := by omega
  have hR : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hp'
  rw [← Nat.cast_sub hp.le, hm, Nat.cast_succ (p - 1 - m), hR,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    falling_eq_descFactorial]
  have h := Nat.factorial_mul_descFactorial (n := p - 1) (k := m) (by omega)
  rw [div_eq_iff (by positivity : ((p - 1 - m).factorial : ℝ) ≠ 0)]
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

/-- The rational upper beta moment used in the Cauchy–Schwarz
remainders, for a right-hand Wishart with b columns. -/
def dimerBetaBound (b m : ℕ) : ℚ :=
  (falling (6 * b - 1) m : ℚ) / ((6 ^ m * falling (b - 1) m : ℕ) : ℚ)

private theorem dimerBetaBound_nonneg (b m : ℕ) : 0 ≤ (dimerBetaBound b m : ℝ) := by
  unfold dimerBetaBound
  simp only [Rat.cast_div, Rat.cast_natCast]
  positivity

private theorem dimerBetaBound_eq_gamma {b m : ℕ} (hb : m < b) :
    (dimerBetaBound b m : ℝ) =
      (6 : ℝ) ^ (-(m : ℝ)) * (Real.Gamma ((b : ℝ) - m) * Real.Gamma (b * 6 : ℕ) /
        (Real.Gamma b * Real.Gamma ((b * 6 : ℕ) - (m : ℝ)))) := by
  have hb6 : m < b * 6 := by omega
  have hz : 0 < (b : ℝ) - m := sub_pos.mpr (by exact_mod_cast hb)
  have hz6 : 0 < ((b * 6 : ℕ) : ℝ) - m := sub_pos.mpr (by exact_mod_cast hb6)
  have hG := gamma_ratio_eq_falling hb
  have hG6 := gamma_ratio_eq_falling hb6
  unfold dimerBetaBound
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 6]
  change (falling (b * 6 - 1) m : ℝ) / (6 ^ m * falling (b - 1) m) = _
  rw [← hG6, ← hG, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hb' : 0 < (b : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  push_cast at hz6 ⊢
  field_simp [(Real.Gamma_pos_of_pos hz).ne', (Real.Gamma_pos_of_pos hz6).ne',
    (Real.Gamma_pos_of_pos hb').ne']

/-- The native inverse angular powers are integrable and bounded by
the rational beta moments used in the certificate. -/
theorem inverseAngular_le_dimerBetaBound {a b m : ℕ} (ha : 0 < a) (hb : m < b) :
    Integrable (fun z : DimerSample a b ↦ (gaussianWishartAngular z.1 z.2 ^ m)⁻¹) (dimerLaw a b) ∧
      (∫ z : DimerSample a b, (gaussianWishartAngular z.1 z.2 ^ m)⁻¹ ∂dimerLaw a b) ≤
        (dimerBetaBound b m : ℝ) := by
  let g (z : DimerSample a b) := (gaussianWishartAngular z.1 z.2 ^ m)⁻¹
  have hg : Measurable g := (measurable_gaussianWishartAngular.pow_const _).inv
  have hPos := gaussianWishartAngular_ae_pos (I := Fin 6) ha (by omega : 0 < b)
  have hNN : 0 ≤ᵐ[dimerLaw a b] g := hPos.mono fun _ h ↦ inv_nonneg.mpr (pow_nonneg h.le _)
  have hEq :
      (fun z : DimerSample a b ↦ ENNReal.ofReal (gaussianWishartAngular z.1 z.2 ^ (-(m : ℝ)))) =ᵐ[dimerLaw a b]
        fun z ↦ ENNReal.ofReal (g z) := by
    filter_upwards [hPos] with z hz
    simp only [g, Real.rpow_neg hz.le, Real.rpow_natCast]
  have h := gaussianWishartAngular_inverse_nat_le (I := Fin 6) ha hb (by simp)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  rw [lintegral_congr_ae hEq, ← ENNReal.ofReal_mul (by positivity), ← dimerBetaBound_eq_gamma hb] at h
  have hFinite : HasFiniteIntegral g (dimerLaw a b) := by
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hNN.mono fun _ hz ↦ Real.enorm_eq_ofReal hz)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hg.aestronglyMeasurable, hFinite⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hNN hg.aestronglyMeasurable, ←
    ENNReal.toReal_ofReal (dimerBetaBound_nonneg b m)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- The normalized radial inverse moment equals the exact rational
charge in the dimer table. -/
theorem inverseRadial_eq_radial {p m : ℕ} (hm : m < p * 6) :
    (∫⁻ x : Sample (Fin p × Fin 6), ENNReal.ofReal (gaussianWishartRadial x ^ (-(m : ℝ)))
      ∂law (Fin p × Fin 6)) = ENNReal.ofReal (radial (6 * p) m : ℝ) := by
  have hp : 0 < p * Fintype.card (Fin 6) := by simp only [Fintype.card_fin]; omega
  have hPos : 0 < ((p * Fintype.card (Fin 6) : ℕ) : ℝ) + -(m : ℝ) := by
    simp only [Fintype.card_fin]
    have h : (m : ℝ) < (p * 6 : ℕ) := by exact_mod_cast hm
    linarith
  rw [gaussianWishartRadial_rpow_lintegral hp hPos, radial]
  congr 1
  simp only [Fintype.card_fin, neg_neg, Real.rpow_natCast, ← sub_eq_add_neg, Rat.cast_div, Rat.cast_natCast,
    Nat.cast_pow, Nat.mul_comm 6]
  rw [← gamma_ratio_eq_falling hm]
  rw [div_div_eq_mul_div]
  push_cast
  rw [mul_div_assoc]

end PEPSProofs.ReadoutBorn.EightDimerCertificate
