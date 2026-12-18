import PEPSProofs.DenseBathGamma
import PEPSProofs.ReadoutDeletionCharge
import PEPSProofs.ReadoutDeletionEightDimerDimensionBasic
import PEPSProofs.ReadoutDeletionEightDimerMoment

/-! Fourth inverse moments of the Gaussian dimer.
The second radial factor cancels the corresponding denominator
in the angular Beta bound. Keep the larger endpoint second. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardNine

theorem gamma_fourth {n : ℕ} (hn : 4 < n) :
    ENNReal.ofReal ((n : ℝ) ^ 4 * (Real.Gamma ((n : ℝ) - 4) / Real.Gamma n)) =
      ENNReal.ofReal (inverseFourth n) := by
  have h := denseBath_bornGammaMeanMoment_neg_nat hn
  norm_num [bornGammaMeanMoment, Finset.prod_range_succ, Real.rpow_neg (Nat.cast_nonneg n)] at h
  unfold inverseFourth
  rw [div_eq_mul_inv, mul_inv, inv_inv] at h
  rw [sub_eq_add_neg, div_eq_mul_inv, one_div]
  convert h using 2 <;> ac_rfl

theorem radial_fourth {p d : ℕ} (h : 4 < p * d) :
    (∫⁻ x, ENNReal.ofReal (gaussianWishartRadial x ^ (-(4 : ℝ))) ∂law (Fin p × Fin d)) =
      ENNReal.ofReal (((p * d : ℕ) : ℝ) ^ 4 *
        (Real.Gamma (((p * d : ℕ) : ℝ) - 4) / Real.Gamma (p * d : ℕ))) := by
  rw [gaussianWishartRadial_rpow_lintegral (by simpa using (show 0 < p * d by omega)) (by
    rw [Fintype.card_fin, ← sub_eq_add_neg]
    exact sub_pos.mpr (by exact_mod_cast h))]
  norm_num [sub_eq_add_neg]

theorem beta_cancel {b d : ℕ} (hb : 4 < b) (hd : 1 < d) :
    ENNReal.ofReal (((b * d : ℕ) : ℝ) ^ 4 *
        (Real.Gamma (((b * d : ℕ) : ℝ) - 4) / Real.Gamma (b * d : ℕ))) *
      (ENNReal.ofReal ((d : ℝ) ^ (-(4 : ℝ))) *
        ENNReal.ofReal (Real.Gamma ((b : ℝ) - 4) * Real.Gamma (b * d : ℕ) /
          (Real.Gamma b * Real.Gamma (((b * d : ℕ) : ℝ) - 4)))) =
      ENNReal.ofReal (inverseFourth b) := by
  have hn : (4 : ℝ) < ((b * d : ℕ) : ℝ) := by
    exact_mod_cast hb.trans_le (Nat.le_mul_of_pos_right b (by omega))
  have h₁ := Real.Gamma_pos_of_pos (sub_pos.mpr hn)
  have h₂ := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((b * d : ℕ) : ℝ))
  rw [← gamma_fourth hb, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by positivity : 0 ≤ (d : ℝ))]
  norm_num only [Real.rpow_ofNat]
  congr 1
  rw [Nat.cast_mul] at h₁ h₂ ⊢
  field_simp

theorem dimer_beta {a b d : ℕ} (ha : 4 < a * d) (hb : 4 < b) (hd : 1 < d) :
    readoutDimerDimensionMoment a b d 4 ≤
      ENNReal.ofReal (inverseFourth (a * d : ℕ) * inverseFourth b) := by
  have ha' : 0 < a := Nat.pos_of_mul_pos_right (by omega : 0 < a * d)
  have hb' : 0 < b := by omega
  have hbd : 4 < b * d := hb.trans_le (Nat.le_mul_of_pos_right b (by omega))
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hβ := gaussianWishartAngular_inverse_nat_le (I := Fin d) ha' hb (by simpa using hd)
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hβ
  rw [readoutDimerDimensionMoment_eq_frobenius ha' hb' (by omega) (by norm_num),
    gaussianDimerFrobenius_rpow_lintegral ha' hb', radial_fourth ha, gamma_fourth ha,
    radial_fourth hbd, mul_assoc]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hβ)).trans_eq ?_
  rw [beta_cancel hb hd, ENNReal.ofReal_mul]
  exact zero_le_one.trans (inverseFourth_one_le (by exact_mod_cast ha))

end PEPSProofs.ReadoutBorn.CheckerboardNine
