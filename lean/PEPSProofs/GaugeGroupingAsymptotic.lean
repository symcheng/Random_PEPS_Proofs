import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-! Counting packed rectangles and the subpolynomial loss from their good-event mass. -/

open Filter
open scoped Topology

namespace PEPSProofs.GaugeGrouping

/-- The manuscript's rectangular packing count. -/
def packedRectangleCount (L h w : ℕ) : ℕ := (L / h) * (L / w)

private theorem twice_packedLength_ge (L k : ℕ) (hk : 0 < k) (hkL : k ≤ L) :
    L ≤ 2 * k * (L / k) := by
  have hquot : 1 ≤ L / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkL)
  have hmod := Nat.mod_lt L hk
  have h := Nat.mod_add_div L k
  have hh : k ≤ k * (L / k) := Nat.le_mul_of_pos_right _ hquot
  simpa only [two_mul, Nat.add_mul] using (show L ≤ k * (L / k) + k * (L / k) by omega)

/-- Packing loses at most a factor of four once the width and height fit. -/
theorem packedRectangleCount_lower (L h w : ℕ) (hh : 0 < h) (hw : 0 < w)
    (hfit : h ≤ L) (wfit : w ≤ L) :
    (L : ℝ) ^ 2 / (4 * h * w) ≤ packedRectangleCount L h w := by
  have hl : (L : ℝ) ≤ 2 * h * (↑(L / h) : ℝ) := by exact_mod_cast twice_packedLength_ge L h hh hfit
  have hr : (L : ℝ) ≤ 2 * w * (↑(L / w) : ℝ) := by exact_mod_cast twice_packedLength_ge L w hw wfit
  have hp : (0 : ℝ) < 4 * h * w := by positivity
  apply (div_le_iff₀ hp).mpr
  calc
    (L : ℝ) ^ 2 ≤ (2 * h * (↑(L / h) : ℝ)) * (2 * w * (↑(L / w) : ℝ)) := by
      rw [sq]
      exact mul_le_mul hl hr (by positivity) (by positivity)
    _ = _ := by push_cast [packedRectangleCount]; ring

/-- Width o(log N/log log N) incurs o(log N) in the logarithm of the rectangle
probability. The input limit is the equivalent quotient formulation. -/
theorem width_mul_log_div_log_tendsto_zero (w : ℕ → ℝ)
    (h₁ : ∀ᶠ n in atTop, 1 ≤ w n)
    (hsmall : Tendsto (fun n : ℕ ↦ w n * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ w n * Real.log (w n) / Real.log n) atTop (𝓝 0) := by
  have hnlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnlog
  have hlogpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := hnlog.eventually_gt_atTop 0
  have hloglogOne : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log n) :=
    hnloglog.eventually_ge_atTop 1
  have hratio : ∀ᶠ n : ℕ in atTop, w n * Real.log (Real.log n) / Real.log n ≤ 1 :=
    (hsmall.eventually_lt_const zero_lt_one).mono fun _ h ↦ h.le
  have hbetween : ∀ᶠ n : ℕ in atTop, 0 ≤ w n * Real.log (w n) / Real.log n ∧
      w n * Real.log (w n) / Real.log n ≤ w n * Real.log (Real.log n) / Real.log n := by
    filter_upwards [h₁, hlogpos, hloglogOne, hratio] with n hw hn hloglog hratio
    have hwp : 0 < w n := zero_lt_one.trans_le hw
    have hwidth : w n ≤ Real.log n := by
      have h := (div_le_iff₀ hn).mp hratio
      have h' := mul_le_mul_of_nonneg_left hloglog hwp.le
      linarith
    exact ⟨div_nonneg (mul_nonneg hwp.le (Real.log_nonneg hw)) hn.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_log hwp hwidth) hwp.le) hn.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (hbetween.mono fun _ h ↦ h.1) (hbetween.mono fun _ h ↦ h.2)

private theorem width_div_log_tendsto_zero (w : ℕ → ℝ)
    (h₁ : ∀ᶠ n in atTop, 1 ≤ w n)
    (hsmall : Tendsto (fun n : ℕ ↦ w n * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ w n / Real.log n) atTop (𝓝 0) := by
  have hnlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogOne : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log n) :=
    (Real.tendsto_log_atTop.comp hnlog).eventually_ge_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
  · filter_upwards [h₁, hnlog.eventually_gt_atTop 0] with n hn hlog
    exact div_nonneg (zero_le_one.trans hn) hlog.le
  · filter_upwards [h₁, hnlog.eventually_gt_atTop 0, hloglogOne] with n hn hlog hloglog
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hn) hloglog) hlog.le

/-- A fixed number of columns added to the budget preserves its growth condition. -/
theorem width_add_const_small (B : ℕ → ℕ) (c : ℕ)
    (hsmall : Tendsto (fun n : ℕ ↦ (B n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((B n + c : ℕ) : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  have hnlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  have h := hsmall.add ((hlog.comp hnlog).const_mul (c : ℝ))
  rw [mul_zero, add_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add]
  ring

/-- A width on the manuscript scale eventually fits in a torus of side `⌊√n⌋`. -/
theorem width_fits_sqrt (w : ℕ → ℕ) (h₁ : ∀ᶠ n in atTop, 1 ≤ w n)
    (hsmall : Tendsto (fun n : ℕ ↦ (w n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, w n ≤ Nat.sqrt n := by
  have hnlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh₁ : ∀ᶠ n in atTop, (1 : ℝ) ≤ w n := h₁.mono fun _ h ↦ by exact_mod_cast h
  have hw := (width_div_log_tendsto_zero (fun n ↦ w n) hh₁ hsmall).eventually_lt_const zero_lt_one
  have hl : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero
  have hs := (hl.comp tendsto_natCast_atTop_atTop).eventually_lt_const zero_lt_one
  filter_upwards [hw, hs, hnlog.eventually_gt_atTop 0, eventually_ge_atTop (1 : ℕ)] with n hw' hs' hlog hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hwidth : (w n : ℝ) ≤ Real.log n := by
    simpa only [one_mul] using ((div_lt_iff₀ hlog).mp hw').le
  have hlogs : Real.log n ≤ Real.sqrt n := by
    simpa only [one_mul] using ((div_lt_iff₀ (Real.sqrt_pos.mpr hn')).mp hs').le
  have hsq := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ w n) (Real.sqrt_nonneg _)).mpr (hwidth.trans hlogs)
  rw [Real.sq_sqrt hn'.le] at hsq
  exact Nat.le_sqrt'.mpr (by exact_mod_cast hsq)

private theorem log_width_div_log_tendsto_zero (w : ℕ → ℝ)
    (h₁ : ∀ᶠ n in atTop, 1 ≤ w n)
    (hsmall : Tendsto (fun n : ℕ ↦ w n * Real.log (Real.log n) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (w n) / Real.log n) atTop (𝓝 0) := by
  have hnlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (width_mul_log_div_log_tendsto_zero w h₁ hsmall) ?_ ?_
  · filter_upwards [h₁, hnlog.eventually_gt_atTop 0] with n hw hn
    exact div_nonneg (Real.log_nonneg hw) hn.le
  · filter_upwards [h₁, hnlog.eventually_gt_atTop 0] with n hw hn
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.log_nonneg hw) hw) hn.le

/-- When width grows sublogarithmically on the manuscript scale, the expected good count
has logarithmic exponent one. Here the logarithmic loss has the exact form from
the entrywise Gaussian bound, allowing any fixed dimensional constants. -/
theorem log_expectedGoodCount_div_log_tendsto_one (w m : ℕ → ℝ) (K c H : ℝ) (hH : 0 < H)
    (h₁ : ∀ᶠ n in atTop, 1 ≤ w n)
    (hsmall : Tendsto (fun n : ℕ ↦ w n * Real.log (Real.log n) / Real.log n) atTop (𝓝 0))
    (hpack : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (H * w n) ≤ m n ∧ m n ≤ n) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.exp (-K * w n * (2 * Real.log (w n) + c)) * m n / 2) /
      Real.log n) atTop (𝓝 1) := by
  have hnlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  have hwlog := log_width_div_log_tendsto_zero w h₁ hsmall
  have hconstant := hnlog.const_div_atTop (Real.log H)
  have hbot : Tendsto (fun n : ℕ ↦ 1 - (Real.log H / Real.log n + Real.log (w n) / Real.log n))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hconstant.add hwlog)
  have hm : Tendsto (fun n : ℕ ↦ Real.log (m n) / Real.log n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot tendsto_const_nhds ?_ ?_
    · filter_upwards [h₁, hpos, hpack, hnlog.eventually_gt_atTop 0] with n hw hn hp hnlog
      have hw' : 0 < w n := zero_lt_one.trans_le hw
      have hraw := Real.log_le_log (div_pos hn (mul_pos hH hw')) hp.1
      rw [Real.log_div hn.ne' (mul_ne_zero hH.ne' hw'.ne'), Real.log_mul hH.ne' hw'.ne'] at hraw
      have hh := div_le_div_of_nonneg_right hraw hnlog.le
      rwa [sub_div, div_self hnlog.ne', add_div] at hh
    · filter_upwards [h₁, hpos, hpack, hnlog.eventually_gt_atTop 0] with n hw hn hp hnlog
      have hmpos := (div_pos hn (mul_pos hH (zero_lt_one.trans_le hw))).trans_le hp.1
      exact (div_le_div_of_nonneg_right (Real.log_le_log hmpos hp.2) hnlog.le).trans_eq
        (div_self hnlog.ne')
  have hw := width_div_log_tendsto_zero w h₁ hsmall
  have hww := width_mul_log_div_log_tendsto_zero w h₁ hsmall
  have hlogTwo := hnlog.const_div_atTop (Real.log 2)
  have he : Tendsto (fun n : ℕ ↦ Real.log (m n) / Real.log n -
      (K * 2 * (w n * Real.log (w n) / Real.log n) + K * c * (w n / Real.log n)) -
      Real.log 2 / Real.log n) atTop (𝓝 1) := by
    simpa using (hm.sub ((hww.const_mul (K * 2)).add (hw.const_mul (K * c)))).sub hlogTwo
  refine he.congr' ?_
  filter_upwards [h₁, hpos, hpack] with n hw hn hp
  have hmpos := (div_pos hn (mul_pos hH (zero_lt_one.trans_le hw))).trans_le hp.1
  rw [Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hmpos.ne') (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' hmpos.ne', Real.log_exp]
  ring

end PEPSProofs.GaugeGrouping
