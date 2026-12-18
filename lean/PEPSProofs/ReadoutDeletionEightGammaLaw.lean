import PEPSProofs.ReadoutDeletionNearHalfGamma
import QICLean.Analysis.BetaHalfLine

/-! General Gamma inverse moments of the Gaussian column energy,
using QICLean's half-line Beta integral. -/

open MeasureTheory QICLean.ComplexGaussian Set
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

theorem gaussianColumnEnergy_inverse_rpow_exact {p : ℕ} {s : ℝ} (hs : 0 < s) (hp : s < p) :
    (∫⁻ x, ENNReal.ofReal (gaussianColumnEnergy x ^ (-s)) ∂law (Fin p)) =
      ENNReal.ofReal (Real.Gamma ((p : ℝ) - s) / Real.Gamma p) := by
  have hp' : 0 < (p : ℝ) := hs.trans hp
  have hpNat : 0 < p := by exact_mod_cast hp'
  have hps : 0 < (p : ℝ) - s := sub_pos.mpr hp
  have hEq : s + ((p : ℝ) - s) = p := by ring
  let f (t : ℝ) := t ^ (s - 1) * (1 + t) ^ (-(p : ℝ))
  have hInt : IntegrableOn f (Ioi (0 : ℝ)) := by
    simpa only [f, hEq] using Real.integrableOn_rpow_mul_one_add_rpow hs hps
  have hGamma : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hPos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ f t / Real.Gamma s := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' := mem_Ioi.mp ht
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht'.le _)
      (Real.rpow_nonneg (by linarith) _)) hGamma.le
  have hRewrite (t : ℝ) : t ^ (s - 1) / Real.Gamma s * (1 + t) ^ (-(p : ℝ)) =
      f t / Real.Gamma s := by unfold f; ring
  rw [gaussianColumnEnergy_inverse_rpow_lintegral hpNat hs]
  simp_rw [hRewrite]
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.div_const _) hPos, integral_div]
  have h := Real.integral_rpow_mul_one_add_rpow hs hps
  rw [hEq] at h
  change ENNReal.ofReal ((∫ t in Ioi (0 : ℝ), f t) / Real.Gamma s) = _
  rw [show (∫ t in Ioi (0 : ℝ), f t) = _ from h]
  congr 1
  field_simp [hGamma.ne', (Real.Gamma_pos_of_pos hp').ne']

end PEPSProofs.ReadoutBorn
