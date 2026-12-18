import PEPSProofs.CheckerboardSevenSpliceRefresh
import PEPSProofs.CheckerboardSevenFanCost

/-! A nonzero residual moment permits detaching the entire squared norm, including zero. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

open SevenGiftCertificate.Retained (inverse_mul)

variable {X B O J : Type*} [MeasurableSpace X] {μ : Measure X}
  [Fintype B] [Fintype O] [Fintype J] {A : X → O → B → ℂ}

omit [Fintype B] [Fintype J] in
theorem column_nonzero [IsProbabilityMeasure μ] (ha : ∀ o b, Measurable (fun x ↦ A x o b))
    (b : B) {r : ℝ} (hr : 1 ≤ r) : columnMoment μ A r b ≠ 0 := by
  have hm : Measurable (fun x ↦ readoutInverseEnergy r (∑ o, ‖A x o b‖ ^ 2)) :=
    (measurable_readoutInverseEnergy r).comp (Finset.measurable_fun_sum _ fun o _ ↦
      (ha o b).norm.pow_const 2)
  apply positive_integral hm
  intro x
  exact (ENNReal.rpow_pos_of_nonneg
    (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) (zero_le_one.trans hr)).ne'

theorem moment_smul (ha : ∀ o b, Measurable (fun x ↦ A x o b)) (a : ℝ)
    (v : Input B J) {r : ℝ} (hr : 1 ≤ r) :
    moment μ A r (a • v) = readoutInverseEnergy r (a ^ 2) * moment μ A r v := by
  unfold moment
  rw [← lintegral_const_mul _ (measurable_inverse ha v r)]
  exact lintegral_congr fun x ↦ by rw [energy_smul, inverse_mul (zero_le_one.trans hr) (sq_nonneg _)]

theorem moment_cost (ha : ∀ o b, Measurable (fun x ↦ A x o b))
    {r : ℝ} (hr : 1 ≤ r) {K : ℝ≥0∞} (hk : K ≠ 0)
    (hu : ∀ v : Input B J, ‖v‖ = 1 → moment μ A r v ≤ K) (ψ : Input B J) :
    moment μ A r ψ ≤ readoutInverseEnergy r (‖ψ‖ ^ 2) * K := by
  by_cases hz : ‖ψ‖ = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), readoutInverseEnergy, ENNReal.ofReal_zero,
      ENNReal.inv_zero, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hr), ENNReal.top_mul hk]
    exact le_top
  let v := ‖ψ‖⁻¹ • ψ
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hz)
  have he : ‖ψ‖ • v = ψ := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hh := moment_smul (μ := μ) ha ‖ψ‖ v hr
  rw [he] at hh
  exact hh.trans_le (mul_le_mul_right (hu v hv) _)

end PEPSProofs.ReadoutBorn.SevenBoundary
