import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The conversion `fd:eq:logfromQ` holds for any finite measure, including
the probability law whose density is a normalized Born tilt. -/

open MeasureTheory

namespace PEPSProofs.ReadoutBorn

private theorem abs_log_le_two_mul_abs_sub_one {z : ℝ} (hz : |z - 1| ≤ 1 / 2) :
    |Real.log z| ≤ 2 * |z - 1| := by
  have hz₀ : 1 / 2 ≤ z := by linarith [(abs_le.mp hz).1]
  have hpos : 0 < z := by linarith
  have hmul : 1 ≤ (1 + 2 * |z - 1|) * z := by
    nlinarith [neg_abs_le (z - 1), mul_nonneg (abs_nonneg (z - 1)) (sub_nonneg.mpr hz₀)]
  have hinv : z⁻¹ ≤ 1 + 2 * |z - 1| := by
    rw [← one_div]
    exact (div_le_iff₀ hpos).mpr hmul
  rw [abs_le]
  constructor
  · linarith [Real.one_sub_inv_le_log_of_pos hpos]
  · linarith [Real.log_le_sub_one_of_pos hpos, le_abs_self (z - 1), abs_nonneg (z - 1)]

/-- A fractional cross-ratio moment and an `L^t` logarithmic moment bound
the first absolute logarithmic moment. -/
theorem integral_abs_log_le_crossRatio_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : Ω → ℝ) (hQ : Measurable Q)
    {s t : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 1 < t)
    (hFrac : Integrable (fun x ↦ |Q x - 1| ^ s) μ)
    (hLog : MemLp (fun x ↦ |Real.log (Q x)|) (ENNReal.ofReal t) μ) :
    let m := (2 : ℝ) ^ s * ∫ x, |Q x - 1| ^ s ∂μ
    (∫ x, |Real.log (Q x)| ∂μ) ≤
      m + (∫ x, |Real.log (Q x)| ^ t ∂μ) ^ (1 / t) * m ^ (1 - 1 / t) := by
  intro m
  let L := fun x ↦ |Real.log (Q x)|
  let F := fun x ↦ (2 * |Q x - 1|) ^ s
  let E : Set Ω := {x | 1 < 2 * |Q x - 1|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((continuous_abs.measurable.comp (hQ.sub_const 1)).const_mul 2)
  have hFn (x : Ω) : 0 ≤ F x := Real.rpow_nonneg (by positivity) _
  have hLn (x : Ω) : 0 ≤ L x := abs_nonneg _
  have hFscale (x : Ω) : F x = (2 : ℝ) ^ s * |Q x - 1| ^ s :=
    Real.mul_rpow (by norm_num) (abs_nonneg _)
  have hFInt : Integrable F μ := by
    rw [funext hFscale]
    exact hFrac.const_mul ((2 : ℝ) ^ s)
  have hM : (∫ x, F x ∂μ) = m := by simp only [hFscale, integral_const_mul, m]
  have hLInt : Integrable L μ :=
    hLog.integrable (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht.le)
  have hGood : (∫ x in Eᶜ, L x ∂μ) ≤ m := by
    calc
      _ ≤ ∫ x in Eᶜ, F x ∂μ := by
        refine integral_mono_ae hLInt.restrict hFInt.restrict ?_
        filter_upwards [ae_restrict_mem hE.compl] with x hx
        have hsmall : 2 * |Q x - 1| ≤ 1 := le_of_not_gt hx
        have hstep : 2 * |Q x - 1| ≤ F x := by
          by_cases hzero : 2 * |Q x - 1| = 0
          · simp [F, hzero, hs.ne']
          · have hp : 0 < 2 * |Q x - 1| := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hsmall hs₁
        exact (abs_log_le_two_mul_abs_sub_one (by linarith)).trans hstep
      _ ≤ ∫ x, F x ∂μ := integral_mono_measure Measure.restrict_le_self (ae_of_all _ hFn) hFInt
      _ = m := hM
  have hProb : μ.real E ≤ m := by
    have hsub : E ⊆ {x | 1 ≤ F x} := by
      intro x hx
      exact (Real.one_rpow s ▸ Real.rpow_le_rpow zero_le_one (le_of_lt hx) hs.le)
    exact (measureReal_mono hsub).trans (by
      rw [← hM]
      simpa only [one_mul] using mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hFn) hFInt 1)
  let u := Real.conjExponent t
  have htu : t.HolderConjugate u := Real.HolderConjugate.conjExponent ht
  have hExp : 1 / u = 1 - 1 / t := by simpa only [one_div] using htu.one_sub_inv.symm
  have hLtInt : Integrable (fun x ↦ L x ^ t) μ := by
    have hpow := hLog.integrable_norm_rpow'
    simpa only [L, Real.norm_eq_abs, abs_abs, ENNReal.toReal_ofReal htu.nonneg] using hpow
  have hLT (x : Ω) : 0 ≤ L x ^ t := Real.rpow_nonneg (hLn x) _
  have hBad : (∫ x in E, L x ∂μ) ≤ (∫ x, L x ^ t ∂μ) ^ (1 / t) * m ^ (1 - 1 / t) := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict E) htu
      (ae_of_all _ hLn) (ae_of_all _ fun _ ↦ zero_le_one) (hLog.restrict E) (memLp_const (1 : ℝ))
    have hh' : (∫ x in E, L x ∂μ) ≤
        (∫ x in E, L x ^ t ∂μ) ^ (1 / t) * (μ.real E) ^ (1 / u) := by
      simpa only [mul_one, Real.one_rpow, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] using hh
    refine hh'.trans ?_
    rw [← hExp]
    exact mul_le_mul
      (Real.rpow_le_rpow (integral_nonneg hLT)
        (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hLT) hLtInt) (by positivity))
      (Real.rpow_le_rpow measureReal_nonneg hProb (one_div_nonneg.mpr htu.symm.nonneg))
      (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg (integral_nonneg hLT) _)
  rw [← integral_add_compl hE hLInt]
  exact (add_le_add hBad hGood).trans_eq (add_comm _ _)

/-- Geometric decay of the fractional moment gives the logarithmic rate
`r ^ (1 - 1 / t)` with a uniform bound on the `t`-th logarithmic moment. -/
theorem integral_abs_log_le_crossRatio_geometric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : Ω → ℝ) (hQ : Measurable Q)
    {s t r C B : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (ht : 1 < t)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hC : 0 ≤ C) (d : ℕ)
    (hFrac : Integrable (fun x ↦ |Q x - 1| ^ s) μ)
    (hLog : MemLp (fun x ↦ |Real.log (Q x)|) (ENNReal.ofReal t) μ)
    (hF : (∫ x, |Q x - 1| ^ s ∂μ) ≤ C * r ^ d)
    (hL : (∫ x, |Real.log (Q x)| ^ t ∂μ) ≤ B) :
    let A := (2 : ℝ) ^ s * C
    let b := 1 - 1 / t
    (∫ x, |Real.log (Q x)| ∂μ) ≤ (A + B ^ (1 / t) * A ^ b) * (r ^ b) ^ d := by
  intro A b
  let m := (2 : ℝ) ^ s * ∫ x, |Q x - 1| ^ s ∂μ
  have hm : 0 ≤ m := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hmBound : m ≤ A * r ^ d := by
    simpa only [A, m, mul_assoc] using mul_le_mul_of_nonneg_left hF (show 0 ≤ (2 : ℝ) ^ s by positivity)
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one (by linarith)).mpr ht.le)
  have hb₁ : b ≤ 1 := sub_le_self _ (by positivity)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hL₀ : 0 ≤ ∫ x, |Real.log (Q x)| ^ t ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ B := hL₀.trans hL
  have hp : (r ^ d) ^ b = (r ^ b) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_comm, Real.rpow_mul hr.le, Real.rpow_natCast]
  have hrate : r ^ d ≤ (r ^ b) ^ d :=
    pow_le_pow_left₀ hr.le (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr₁ hb₁) _
  have hmRpow : m ^ b ≤ A ^ b * (r ^ b) ^ d := by
    calc
      _ ≤ (A * r ^ d) ^ b := Real.rpow_le_rpow hm hmBound hb
      _ = _ := by rw [Real.mul_rpow hA (pow_nonneg hr.le _), hp]
  refine (integral_abs_log_le_crossRatio_moments μ Q hQ hs hs₁ ht hFrac hLog).trans ?_
  calc
    _ ≤ A * (r ^ b) ^ d + B ^ (1 / t) * (A ^ b * (r ^ b) ^ d) :=
      add_le_add (hmBound.trans (mul_le_mul_of_nonneg_left hrate hA))
        (mul_le_mul (Real.rpow_le_rpow hL₀ hL (by positivity)) hmRpow (Real.rpow_nonneg hm _)
          (Real.rpow_nonneg hB _))
    _ = _ := by ring

end PEPSProofs.ReadoutBorn
