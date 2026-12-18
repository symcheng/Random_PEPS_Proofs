import PEPSProofs.Cavity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The logarithmic stability inequality for the rank-one physical readouts
in the proof of `ext:cor:frontierobservables`. -/

namespace PEPSProofs

open MeasureTheory
open scoped ENNReal

private theorem log_ratio_le_quarter {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    Real.log a - Real.log b ≤ 4 * (a - b) ^ (1 / 4 : ℝ) * b ^ (-(1 / 4) : ℝ) := by
  have ha : 0 < a := hb.trans_le h
  let t := (a - b) / b
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) hb.le
  have hpos : 0 < (1 + t) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow (by linarith : 0 < 1 + t)] at hlog
  have hpower := Real.rpow_add_le_add_rpow (by norm_num : (0 : ℝ) ≤ 1) ht
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  rw [Real.one_rpow] at hpower
  rw [← Real.log_div ha.ne' hb.ne', show a / b = 1 + t by dsimp [t]; field_simp; ring]
  have hcalc : Real.log (1 + t) ≤ 4 * t ^ (1 / 4 : ℝ) := by linarith
  refine hcalc.trans_eq ?_
  dsimp only [t]
  rw [Real.div_rpow (sub_nonneg.mpr h) hb.le, Real.rpow_neg hb.le, div_eq_mul_inv, mul_assoc]

theorem abs_log_sub_le_quarter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤
      4 * |a - b| ^ (1 / 4 : ℝ) * (a ^ (-(1 / 4) : ℝ) + b ^ (-(1 / 4) : ℝ)) := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (log_ratio_le_quarter hb h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)) (by positivity))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha h)), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (log_ratio_le_quarter ha h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hb.le _)) (by positivity))

private theorem quarter_product_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d a : Ω → ℝ) (hd : ∀ x, 0 ≤ d x) (ha : ∀ᵐ x ∂μ, 0 < a x)
    (hmd : Measurable d) (hma : Measurable a) (hid : Integrable d μ)
    (hia : Integrable (fun x ↦ a x ^ (-(1 / 3) : ℝ)) μ) :
    let f := fun x ↦ d x ^ (1 / 4 : ℝ) * a x ^ (-(1 / 4) : ℝ)
    Integrable f μ ∧
      (∫ x, f x ∂μ) ≤ (∫ x, d x ∂μ) ^ (1 / 4 : ℝ) *
        (∫ x, a x ^ (-(1 / 3) : ℝ) ∂μ) ^ (3 / 4 : ℝ) := by
  let u := fun x ↦ d x ^ (1 / 4 : ℝ)
  let v := fun x ↦ a x ^ (-(1 / 4) : ℝ)
  have hu₀ : ∀ᵐ x ∂μ, 0 ≤ u x := ae_of_all _ (fun x ↦ Real.rpow_nonneg (hd x) _)
  have hv₀ : ∀ᵐ x ∂μ, 0 ≤ v x := ha.mono (fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hu : (fun x ↦ u x ^ (4 : ℝ)) = d := by
    funext x
    simp [u, ← Real.rpow_mul (hd x)]
  have hv : (fun x ↦ v x ^ (4 / 3 : ℝ)) =ᵐ[μ] fun x ↦ a x ^ (-(1 / 3) : ℝ) := by
    filter_upwards [ha] with x hx
    norm_num [v, ← Real.rpow_mul hx.le]
  have hpu : MemLp u (ENNReal.ofReal 4) μ := by
    refine (integrable_norm_rpow_iff (hmd.pow_const _).aestronglyMeasurable (by simp) (by simp)).mp ?_
    refine hid.congr ?_
    filter_upwards [hu₀] with x hx
    rw [Real.norm_of_nonneg hx, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4),
      congrFun hu x]
  have hpv : MemLp v (ENNReal.ofReal (4 / 3)) μ := by
    refine (integrable_norm_rpow_iff (hma.pow_const _).aestronglyMeasurable (by norm_num) (by simp)).mp ?_
    refine hia.congr ?_
    filter_upwards [hv, hv₀] with x hx hx₀
    rw [Real.norm_of_nonneg hx₀, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4 / 3), hx]
  have hconj : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1 : ℝ) < 4)]
    norm_num
  let _ := hconj.ennrealOfReal
  refine ⟨hpu.integrable_mul hpv, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj hu₀ hv₀ hpu hpv
  rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num, hu, integral_congr_ae hv] at h
  exact h

private theorem inverse_third_of_inverse_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a : Ω → ℝ} (ha : Measurable a) (hpos : ∀ᵐ x ∂μ, 0 < a x)
    (hint : Integrable (fun x ↦ a x ^ (-(1 / 2) : ℝ)) μ) :
    Integrable (fun x ↦ a x ^ (-(1 / 3) : ℝ)) μ := by
  refine ((integrable_const 1).add hint).mono' (ha.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hpos] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  by_cases h : a x ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (by norm_num)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))

theorem integral_inverse_third_le_one_add_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → ℝ} (ha : Measurable a) (hpos : ∀ᵐ x ∂μ, 0 < a x)
    (hint : Integrable (fun x ↦ a x ^ (-(1 / 2) : ℝ)) μ) :
    (∫ x, a x ^ (-(1 / 3) : ℝ) ∂μ) ≤ 1 + ∫ x, a x ^ (-(1 / 2) : ℝ) ∂μ := by
  have hthird := inverse_third_of_inverse_half ha hpos hint
  have hAE : ∀ᵐ x ∂μ, a x ^ (-(1 / 3) : ℝ) ≤ 1 + a x ^ (-(1 / 2) : ℝ) := by
    filter_upwards [hpos] with x hx
    by_cases h : a x ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (by norm_num)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  exact (integral_mono_ae hthird ((integrable_const 1).add hint) hAE).trans_eq (by
    change (∫ x, (1 : ℝ) + a x ^ (-(1 / 2) : ℝ) ∂μ) = _
    rw [integral_add (integrable_const (1 : ℝ)) hint]
    simp)

/-- Positive projected readouts with inverse half moments turn a mean
absolute readout error into a quarter-power mean logarithmic error. -/
theorem integral_abs_log_sub_of_inverse_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hpa : ∀ᵐ x ∂μ, 0 < a x) (hpb : ∀ᵐ x ∂μ, 0 < b x)
    (hi : Integrable (fun x ↦ |a x - b x|) μ)
    (hia : Integrable (fun x ↦ a x ^ (-(1 / 2) : ℝ)) μ)
    (hib : Integrable (fun x ↦ b x ^ (-(1 / 2) : ℝ)) μ) :
    let error := fun x ↦ |Real.log (a x) - Real.log (b x)|
    Integrable error μ ∧
      (∫ x, error x ∂μ) ≤ 4 * (∫ x, |a x - b x| ∂μ) ^ (1 / 4 : ℝ) *
        ((∫ x, a x ^ (-(1 / 3) : ℝ) ∂μ) ^ (3 / 4 : ℝ) +
          (∫ x, b x ^ (-(1 / 3) : ℝ) ∂μ) ^ (3 / 4 : ℝ)) := by
  let d := fun x ↦ |a x - b x|
  let A := fun x ↦ d x ^ (1 / 4 : ℝ) * a x ^ (-(1 / 4) : ℝ)
  let B := fun x ↦ d x ^ (1 / 4 : ℝ) * b x ^ (-(1 / 4) : ℝ)
  have hmd : Measurable d := continuous_abs.measurable.comp (ha.sub hb)
  obtain ⟨hA, hAb⟩ := quarter_product_mean d a (fun _ ↦ abs_nonneg _) hpa hmd ha hi
    (inverse_third_of_inverse_half ha hpa hia)
  obtain ⟨hB, hBb⟩ := quarter_product_mean d b (fun _ ↦ abs_nonneg _) hpb hmd hb hi
    (inverse_third_of_inverse_half hb hpb hib)
  have hAB : Integrable (fun x ↦ 4 * (A x + B x)) μ := (hA.add hB).const_mul 4
  have hdom : ∀ᵐ x ∂μ, |Real.log (a x) - Real.log (b x)| ≤ 4 * (A x + B x) := by
    filter_upwards [hpa, hpb] with x hxa hxb
    simpa only [A, B, d, mul_add, mul_assoc] using abs_log_sub_le_quarter hxa hxb
  have hmeas : AEStronglyMeasurable (fun x ↦ |Real.log (a x) - Real.log (b x)|) μ :=
    (continuous_abs.measurable.comp (ha.log.sub hb.log)).aestronglyMeasurable
  have herr := hAB.mono' hmeas (hdom.mono (fun _ hx ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hx))
  refine ⟨herr, (integral_mono_ae herr hAB hdom).trans ?_⟩
  change (∫ x, 4 * (A x + B x) ∂μ) ≤ _
  rw [integral_const_mul, integral_add hA hB, mul_assoc]
  have h₄ : (0 : ℝ) ≤ 4 := by norm_num
  exact mul_le_mul_of_nonneg_left ((add_le_add hAb hBb).trans_eq (mul_add _ _ _).symm) h₄

/-- Convert the two expected log errors of the projected and ordinary
readouts into a relative guarantee for their ratio. -/
theorem normalized_readout_ratio_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (a b a' b' : Ω → ℝ) {ε η : ℝ} (hε : 0 < ε)
    (hpos : ∀ᵐ x ∂μ, 0 < a x ∧ 0 < b x ∧ 0 < a' x ∧ 0 < b' x)
    (hmeas : Measurable a) (hmeas' : Measurable b) (htrunc : Measurable a') (htrunc' : Measurable b')
    (ha : Integrable (fun x ↦ |Real.log (a' x) - Real.log (a x)|) μ)
    (hb : Integrable (fun x ↦ |Real.log (b' x) - Real.log (b x)|) μ)
    (hbudget : (∫ x, |Real.log (a' x) - Real.log (a x)| ∂μ) +
      (∫ x, |Real.log (b' x) - Real.log (b x)| ∂μ) ≤ η * Real.log (1 + ε)) :
    μ.real {x | |a' x / b' x - a x / b x| > ε * (a x / b x)} ≤ η := by
  let errorA := fun x ↦ |Real.log (a' x) - Real.log (a x)|
  let errorB := fun x ↦ |Real.log (b' x) - Real.log (b x)|
  let error := fun x ↦ |Real.log (a' x / b' x) - Real.log (a x / b x)|
  have hle : ∀ᵐ x ∂μ, error x ≤ errorA x + errorB x := by
    filter_upwards [hpos] with x hx
    dsimp only [error, errorA, errorB]
    rw [Real.log_div hx.2.2.1.ne' hx.2.2.2.ne', Real.log_div hx.1.ne' hx.2.1.ne',
      show (Real.log (a' x) - Real.log (b' x)) - (Real.log (a x) - Real.log (b x)) =
        (Real.log (a' x) - Real.log (a x)) - (Real.log (b' x) - Real.log (b x)) by ring]
    exact abs_sub _ _
  have he : Measurable error := continuous_abs.measurable.comp
    (((htrunc.div htrunc').log).sub ((hmeas.div hmeas').log))
  have hab : Integrable (fun x ↦ errorA x + errorB x) μ := ha.add hb
  have hi : Integrable error μ := hab.mono' he.aestronglyMeasurable (hle.mono (fun _ hx ↦ by
    simpa only [error, Real.norm_eq_abs, abs_abs] using hx))
  have hint : ∫ x, error x ∂μ ≤ η * Real.log (1 + ε) := by
    refine (integral_mono_ae hi hab hle).trans ?_
    simpa only [errorA, errorB, integral_add ha hb] using hbudget
  have hsafe : ∀ᵐ x ∂μ, ∀ i ∈ (Finset.univ : Finset Unit), 0 < a x / b x ∧ 0 < a' x / b' x :=
    hpos.mono (fun _ hx _ _ ↦ ⟨div_pos hx.1 hx.2.1, div_pos hx.2.2.1 hx.2.2.2⟩)
  simpa using cavity_product_relative_error μ (Finset.univ : Finset Unit)
    (fun _ x ↦ a x / b x) (fun _ x ↦ a' x / b' x) 1 ε η
    (fun _ ↦ η * Real.log (1 + ε)) zero_lt_one hε hsafe (fun _ _ ↦ hi) (fun _ _ ↦ hint) (by simp)

end PEPSProofs
