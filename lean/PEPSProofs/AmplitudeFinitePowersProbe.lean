import PEPSProofs.BornClosedProbeMoments
import PEPSProofs.ProjectedLogReadout
import PEPSProofs.ProjectedGaussianMoments
import PEPSProofs.FrontierReadout

/-! A dimension-free logarithmic readout estimate for one Gaussian row. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open QICLean.ComplexGaussian ReadoutBorn
open scoped Matrix ComplexOrder ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The negative half moment is bounded independently of the bond dimension. -/
theorem probe_half {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let f := fun x : Sample (Fin 1 × I) ↦ gaussianProbeTrace ρ x ^ (-(1 / 2) : ℝ)
    Integrable f (law (Fin 1 × I)) ∧ (∫ x, f x ∂law (Fin 1 × I)) ≤ Real.Gamma (1 / 2) := by
  intro f
  have hi := (gaussianProbeTrace_inverse_half_bound (p := 1) one_pos ρ hρ ht).1
  refine ⟨hi, ?_⟩
  have h := gaussianProbeTrace_rpow_lintegral_le_gamma (p := 1) one_pos ρ hρ ht
    (s := -(1 / 2)) (Or.inl (by norm_num)) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((gaussianProbeTrace_ae_pos_of_pos one_pos ρ hρ ht).mono fun _ hx ↦
      Real.rpow_nonneg hx.le _)] at h
  norm_num [show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num, Real.Gamma_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le).mp h

def logFactor : ℝ := 4 * ((1 + Real.Gamma (1 / 2)) ^ (3 / 4 : ℝ) + 1)

theorem logFactor_pos : 0 < logFactor := by
  unfold logFactor
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mean_log_of_deviation {V : Ω → ℝ} (hm : Measurable V) (hp : ∀ᵐ x ∂μ, 0 < V x)
    (hi : Integrable (fun x ↦ V x ^ (-(1 / 2) : ℝ)) μ)
    (hh : (∫ x, V x ^ (-(1 / 2) : ℝ) ∂μ) ≤ Real.Gamma (1 / 2))
    (hd : Integrable (fun x ↦ |V x - 1|) μ) :
    Integrable (fun x ↦ Real.log (V x)) μ ∧
      (∫ x, |Real.log (V x)| ∂μ) ≤ logFactor * (∫ x, |V x - 1| ∂μ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hint, hb⟩ := integral_abs_log_sub_of_inverse_half hm (measurable_const (a := (1 : ℝ)))
    hp (ae_of_all _ fun _ ↦ zero_lt_one) hd hi (integrable_const _)
  simp only [Real.log_one, sub_zero, Real.one_rpow, integral_const, probReal_univ, one_smul] at hint hb
  refine ⟨(integrable_norm_iff (Real.measurable_log.comp hm).aestronglyMeasurable).mp hint, ?_⟩
  have h₃ := (integral_inverse_third_le_one_add_half hm hp hi).trans (add_le_add_right hh 1)
  have h₄ := Real.rpow_le_rpow
    (integral_nonneg_of_ae (hp.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)) h₃
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  unfold logFactor
  rw [mul_right_comm]
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add_left h₄ 1)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)))

theorem mean_log_of_variance {V : Ω → ℝ} (hm : Measurable V) (hp : ∀ᵐ x ∂μ, 0 < V x)
    (hi : Integrable (fun x ↦ V x ^ (-(1 / 2) : ℝ)) μ)
    (hh : (∫ x, V x ^ (-(1 / 2) : ℝ) ∂μ) ≤ Real.Gamma (1 / 2))
    (hv : Integrable (fun x ↦ (V x - 1) ^ 2) μ) :
    Integrable (fun x ↦ Real.log (V x)) μ ∧
      (∫ x, |Real.log (V x)| ∂μ) ≤ logFactor * (∫ x, (V x - 1) ^ 2 ∂μ) ^ (1 / 8 : ℝ) := by
  obtain ⟨hd, hu⟩ := integral_norm_le_sqrt_second_moment μ (fun x ↦ V x - 1)
    (hm.sub measurable_const).aestronglyMeasurable (by simpa [Real.norm_eq_abs] using hv)
  simp only [Real.norm_eq_abs, sq_abs] at hd hu
  obtain ⟨hint, h⟩ := mean_log_of_deviation hm hp hi hh hd
  refine ⟨hint, h.trans (mul_le_mul_of_nonneg_left ?_ logFactor_pos.le)⟩
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hu
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

end PEPSProofs.AmplitudeFinitePowers
