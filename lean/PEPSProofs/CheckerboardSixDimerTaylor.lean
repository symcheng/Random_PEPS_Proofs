import PEPSProofs.CheckerboardSixDimerTail
import PEPSProofs.CheckerboardSevenDimerSmallEndpoints

/-! Shifted order-8/3 angular estimate for the six-row dimers in
ext:thm:checkerboardsixthree. The polynomial stays real-valued:
its signed terms must be integrated before taking an upper bound. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

open SevenDimerCertificate (inverseTaylorCoeff inverse_eightThird_le_taylor_twelve_on)

def sixDimerTaylor (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 12, (inverseTaylorCoeff (8 / 3) j : ℝ) * (1 - t) ^ j

theorem sixDimerTail_eq {t : ℝ} (ht : 0 < t) :
    sixDimerTail t = ENNReal.ofReal
      ((1 - t) ^ 12 * ((t ^ 3)⁻¹ + 12 * (t ^ 2)⁻¹ + 78 * t⁻¹)) := by
  simp only [sixDimerTail, Fin.sum_univ_three]
  norm_num [Nat.choose, abs_of_pos (inv_pos.mpr ht), abs_of_pos (inv_pos.mpr (pow_pos ht 2)),
    abs_of_pos (inv_pos.mpr (pow_pos ht 3))]
  rw [mul_add, mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [mul_left_comm ((1 - t) ^ 12) 12, mul_left_comm ((1 - t) ^ 12) 78,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 78)]
  norm_num

theorem sixDimerTaylor_upper {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 24) :
    t ^ (-(8 / 3 : ℝ)) ≤ sixDimerTaylor t + (1701 / 1000 : ℝ) * (sixDimerTail t).toReal := by
  have hp := ht.1
  rw [sixDimerTail_eq hp, ENNReal.toReal_ofReal (by positivity)]
  exact inverse_eightThird_le_taylor_twelve_on hp ht.2

/-- The angular correction before multiplication by the Taylor factor. -/
def sixDimerCorrection (b : ℕ) (g : Fin 3) (c : ℚ) : ℝ≥0∞ :=
  (∫⁻ t, ENNReal.ofReal ((1 - t) ^ 24) ∂sixDimerShiftLaw b c g) ^ (1 / 2 : ℝ) *
    ∑ r : Fin 3, (Nat.choose (11 + r.val) r.val : ℝ≥0∞) *
      ENNReal.ofReal (sixDimerRemainderQ b (2 ^ g.val) (2 * (3 - r.val)) c : ℝ) ^ (1 / 2 : ℝ)

theorem sixDimerCorrection_ne_top {b : ℕ} (hb : 0 < b) (g : Fin 3) (c : ℚ) (hc : 1 ≤ c) :
    sixDimerCorrection b g c ≠ ⊤ := by
  have hint : Integrable (fun t : ℝ ↦ (1 - t) ^ 24) (sixDimerShiftLaw b c g) :=
    sixDimerShiftLaw_integrable hb c hc g (by fun_prop)
  unfold sixDimerCorrection
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun t ↦ by
    show 0 ≤ (1 - t) ^ 24
    positivity))]
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ?_
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

theorem measurable_sixDimerTail : Measurable sixDimerTail := by
  unfold sixDimerTail
  refine Finset.measurable_fun_sum _ (fun r _ ↦ ?_)
  exact measurable_const.mul (((measurable_const.sub measurable_id).pow_const 12).mul
    (continuous_abs.measurable.comp (measurable_id.pow_const (3 - r.val)).inv)).ennreal_ofReal

/-- Integrated order-8/3 bound for all 18 shifted six-row laws. Both
terms on the right now require only ordinary moments through order 24
and the rational inverse prices from the exchanged-end certificate. -/
theorem sixDimer_shifted_eightThird (p : Fin 2) (j g : Fin 3) (c : ℚ) (hc : 1 ≤ c) :
    let b := (3 + p.val) * 6 ^ (j.val + 1)
    let μ := sixDimerShiftLaw b c g
    Integrable (fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) μ ∧
    (∫ t, t ^ (-(8 / 3 : ℝ)) ∂μ) ≤
      (∫ t, sixDimerTaylor t ∂μ) + (1701 / 1000 : ℝ) * (sixDimerCorrection b g c).toReal := by
  intro b μ
  have hb : 0 < b := by unfold b; positivity
  have hC := sixDimerCorrection_ne_top hb g c hc
  have hle : (∫⁻ t, sixDimerTail t ∂μ) ≤ sixDimerCorrection b g c :=
    sixDimer_tail_le p j g c (zero_lt_one.trans_le hc)
  have hfin := ne_top_of_le_ne_top hC hle
  have hT := integrable_toReal_of_lintegral_ne_top measurable_sixDimerTail.aemeasurable hfin
  have hP : Integrable sixDimerTaylor μ :=
    sixDimerShiftLaw_integrable hb c hc g (by unfold sixDimerTaylor; fun_prop)
  have hG := hP.add (hT.const_mul (1701 / 1000 : ℝ))
  have hUpper := (sixDimerShiftLaw_support hb c hc g).mono fun _ ht ↦ sixDimerTaylor_upper ht
  have hInt : Integrable (fun t : ℝ ↦ t ^ (-(8 / 3 : ℝ))) μ := by
    refine hG.mono' (by fun_prop) ?_
    filter_upwards [sixDimerShiftLaw_support hb c hc g] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact sixDimerTaylor_upper ht
  refine ⟨hInt, (integral_mono_ae hInt hG hUpper).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hP (hT.const_mul _), integral_const_mul,
    integral_toReal measurable_sixDimerTail.aemeasurable
      (ae_lt_top measurable_sixDimerTail hfin)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC hle) (by norm_num))

end PEPSProofs.ReadoutBorn
