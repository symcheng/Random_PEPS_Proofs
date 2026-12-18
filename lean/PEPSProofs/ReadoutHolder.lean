import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two Cauchy–Schwarz steps for an activity and its two inverse
cavity ratios evaluated on the same exterior-conditioned sample. -/

open MeasureTheory

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- No independence among the activity and the cavity ratios is needed. -/
theorem readout_holder_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T a b : Ω → ℝ) (hTm : AEStronglyMeasurable T μ)
    (ham : AEStronglyMeasurable a μ) (hbm : AEStronglyMeasurable b μ)
    (ha : 0 ≤ᵐ[μ] a) (hb : 0 ≤ᵐ[μ] b)
    (hT : Integrable (fun x ↦ T x ^ 2) μ)
    (ha₄ : Integrable (fun x ↦ a x ^ 4) μ) (hb₄ : Integrable (fun x ↦ b x ^ 4) μ) :
    (∫ x, |T x| * (a x * b x) ∂μ) ≤
      Real.sqrt (∫ x, T x ^ 2 ∂μ) * Real.sqrt (Real.sqrt (∫ x, a x ^ 4 ∂μ) * Real.sqrt (∫ x, b x ^ 4 ∂μ)) := by
  let F (x : Ω) := |T x|
  let A₂ (x : Ω) := a x ^ 2
  let B₂ (x : Ω) := b x ^ 2
  let P (x : Ω) := a x * b x
  have hFm : AEStronglyMeasurable F μ := by simpa only [F, Real.norm_eq_abs] using hTm.norm
  have hAm : AEStronglyMeasurable A₂ μ := ham.pow 2
  have hBm : AEStronglyMeasurable B₂ μ := hbm.pow 2
  have hPm : AEStronglyMeasurable P μ := ham.mul hbm
  have hF : MemLp F 2 μ :=
    (memLp_two_iff_integrable_sq hFm).mpr (by simpa only [F, sq_abs] using hT)
  have hA₂ : MemLp A₂ 2 μ :=
    (memLp_two_iff_integrable_sq hAm).mpr (by simpa only [A₂, ← pow_mul] using ha₄)
  have hB₂ : MemLp B₂ 2 μ :=
    (memLp_two_iff_integrable_sq hBm).mpr (by simpa only [B₂, ← pow_mul] using hb₄)
  have hI : Integrable (fun x ↦ A₂ x * B₂ x) μ := hA₂.integrable_mul hB₂
  have hP : MemLp P 2 μ :=
    (memLp_two_iff_integrable_sq hPm).mpr (by simpa only [P, mul_pow, A₂, B₂] using hI)
  have hF0 : 0 ≤ᵐ[μ] F := ae_of_all _ fun x ↦ abs_nonneg _
  have hP0 : 0 ≤ᵐ[μ] P := by
    filter_upwards [ha, hb] with x hx hy
    exact mul_nonneg hx hy
  have hA20 : 0 ≤ᵐ[μ] A₂ := ae_of_all _ fun x ↦ sq_nonneg _
  have hB20 : 0 ≤ᵐ[μ] B₂ := ae_of_all _ fun x ↦ sq_nonneg _
  have h_first := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    hF0 hP0 (by simpa using hF) (by simpa using hP)
  have h_second := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    hA20 hB20 (by simpa using hA₂) (by simpa using hB₂)
  simp only [F, P, Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs, mul_pow] at h_first
  simp only [A₂, B₂, Real.rpow_two, ← Real.sqrt_eq_rpow, ← pow_mul] at h_second
  exact h_first.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_second) (Real.sqrt_nonneg _))

end PEPSProofs.ReadoutBorn
