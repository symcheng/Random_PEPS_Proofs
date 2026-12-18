import PEPSProofs.ReadoutDeletionEightGammaMoments
import Mathlib.Data.Nat.Choose.Sum

/-! Exact inverse moments of the ratio of two independent Gamma
registers, in a finite sum that keeps the integer order explicit. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

private theorem readoutGamma_ae_pos (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, 0 < x := by
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
  unfold gammaMeasure
  rw [ae_withDensity_iff hm]
  have hNE : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hNE] with x hx hn
  by_contra! h
  exact hn (gammaPDF_of_neg (lt_of_le_of_ne h hx))

/-- A Gamma ratio has the inverse moments obtained by expanding its
integer power before taking the product expectation. -/
theorem readoutGammaRatio_inverse_nat_lintegral {a b : ℝ} {m : ℕ} (ha : (m : ℝ) < a) (hb : 0 < b) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((z.1 / (z.1 + z.2)) ^ (-(m : ℝ)))
      ∂(gammaMeasure a 1).prod (gammaMeasure b 1)) =
      ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal
        ((Nat.choose m j : ℝ) * (Real.Gamma (a - j) / Real.Gamma a) * (Real.Gamma (b + j) / Real.Gamma b)) := by
  let μ := gammaMeasure a 1
  let ν := gammaMeasure b 1
  have ha' : 0 < a := (Nat.cast_nonneg m).trans_lt ha
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure ha' zero_lt_one
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let A (j : ℕ) (x : ℝ) := ENNReal.ofReal (x ^ (-(j : ℝ)))
  let B (j : ℕ) (y : ℝ) := ENNReal.ofReal (y ^ (j : ℝ))
  let c (j : ℕ) := ENNReal.ofReal (Nat.choose m j : ℝ)
  have hPos : ∀ᵐ z : ℝ × ℝ ∂μ.prod ν, 0 < z.1 ∧ 0 < z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (readoutGamma_ae_pos a)).and
      (Measure.quasiMeasurePreserving_snd.ae (readoutGamma_ae_pos b))
  have hEq :
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 / (z.1 + z.2)) ^ (-(m : ℝ)))) =ᵐ[μ.prod ν]
        (fun z ↦ ∑ j ∈ Finset.range (m + 1), c j * (A j z.1 * B j z.2)) := by
    filter_upwards [hPos] with z hz
    have hBinom : (z.1 / (z.1 + z.2)) ^ (-(m : ℝ)) =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (z.1 ^ (-(j : ℝ)) * z.2 ^ (j : ℝ)) := by
      rw [Real.rpow_neg (div_nonneg hz.1.le (add_nonneg hz.1.le hz.2.le)), Real.rpow_natCast,
        ← inv_pow, inv_div, add_div, div_self hz.1.ne', add_comm, add_pow]
      simp only [one_pow, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_neg hz.1.le, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_eq_mul_inv]
      ac_rfl
    rw [hBinom, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg hz.2.le _)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hz.1.le _)]
  have hAm (j : ℕ) : Measurable (A j) := (measurable_id'.pow_const _).ennreal_ofReal
  have hBm (j : ℕ) : Measurable (B j) := (measurable_id'.pow_const _).ennreal_ofReal
  have hProd (j : ℕ) : Measurable (fun z : ℝ × ℝ ↦ A j z.1 * B j z.2) :=
    ((hAm j).comp measurable_fst).mul ((hBm j).comp measurable_snd)
  rw [lintegral_congr_ae hEq, lintegral_finsetSum _ (fun j _ ↦
    (show Measurable (fun z : ℝ × ℝ ↦ c j * (A j z.1 * B j z.2)) from measurable_const.mul (hProd j)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hja : (j : ℝ) < a := by
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (by exact_mod_cast hjm : (j : ℝ) ≤ m).trans_lt ha
  have hApos : 0 < a + -(j : ℝ) := by linarith
  have hBpos : 0 < b + (j : ℝ) := hb.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [lintegral_const_mul _ (hProd j), lintegral_prod_mul (hAm j).aemeasurable (hBm j).aemeasurable]
  have hA := readoutGamma_rpow_lintegral ha' hApos
  have hB := readoutGamma_rpow_lintegral hb hBpos
  change (∫⁻ x, A j x ∂μ) = _ at hA
  change (∫⁻ y, B j y ∂ν) = _ at hB
  rw [hA, hB, ← sub_eq_add_neg,
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hja)).le (Real.Gamma_pos_of_pos ha').le)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  change _ * (_ * _) = (_ * _) * _
  rw [mul_assoc]

end PEPSProofs.ReadoutBorn
