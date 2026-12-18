import PEPSProofs.BornSparseTwoTorus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real

/-! The last implication of `thm:signedlocalproducts` on the original
labelled Gaussian torus. Use a nonnegative extended expectation, so no
integrability of a measurable estimator or its relative error is needed. -/

namespace PEPSProofs

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Markov's lower bound in terms of the probability of *strict* success. -/
theorem signedLocal_mean_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Ω → ℝ) (hE : Measurable E) (ε : ℝ) (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε * (1 - μ.real {ω | E ω < ε})) ≤ ∫⁻ ω, ENNReal.ofReal (E ω) ∂μ := by
  have hs : MeasurableSet {ω | E ω < ε} := measurableSet_lt hE measurable_const
  rw [← probReal_compl_eq_one_sub hs, ENNReal.ofReal_mul hε, ofReal_measureReal]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := μ) hE.ennreal_ofReal (ENNReal.ofReal ε))
  refine mul_le_mul' le_rfl (measure_mono ?_)
  intro ω hω
  exact ENNReal.ofReal_le_ofReal (le_of_not_gt hω)

/-- A separate probability space is allowed for each side length.
Taking the threshold to one from below never interchanges an integral
and a limit of estimators. -/
theorem signedLocal_mean_liminf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (E : ∀ n, Ω n → ℝ) (hE : ∀ n, Measurable (E n))
    (hSuccess : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (μ n).real {ω | E n ω < ε}) atTop (𝓝 0)) :
    1 ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (E n ω) ∂μ n) atTop := by
  have hOne : Tendsto ENNReal.ofReal (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
  apply le_of_tendsto hOne
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with ε hε hpos
  have hLim : Tendsto (fun n ↦ ENNReal.ofReal (ε * (1 - (μ n).real {ω | E n ω < ε})))
      atTop (𝓝 (ENNReal.ofReal ε)) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := ε)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hSuccess ε hpos hε)))
  rw [← hLim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n ↦ signedLocal_mean_ge (μ n) (E n) (hE n) ε hpos.le)

/-- Relative error from the original independent tensors at p = D = 2.
Index n denotes the positive side length n+1. -/
noncomputable def signedLocalRelativeError (n : ℕ)
    (estimate : nativeTorusSamples (n+1) 2 2 → ℂ) (x : nativeTorusSamples (n+1) 2 2) : ℝ :=
  ‖estimate x / (nativeTorusSquaredNorm (nativeTorusGaussianRows x) : ℂ) - 1‖

/-- The probability conclusion of the paper implies its mean conclusion
for every measurable sequence of complex estimators on the original tori. -/
theorem signedLocal_native_mean_liminf
    (estimate : ∀ n : ℕ, nativeTorusSamples (n+1) 2 2 → ℂ) (hm : ∀ n, Measurable (estimate n))
    (hSuccess : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n ↦ (nativeTorusLaw (n+1) 2 2).real
        {x | signedLocalRelativeError n (estimate n) x < ε}) atTop (𝓝 0)) :
    1 ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (signedLocalRelativeError n (estimate n) x)
      ∂nativeTorusLaw (n+1) 2 2) atTop := by
  refine signedLocal_mean_liminf (fun n ↦ nativeTorusLaw (n+1) 2 2)
    (fun n ↦ signedLocalRelativeError n (estimate n)) ?_ hSuccess
  intro n
  have hZ := measurable_nativeTorusSquaredNorm_gaussianRows (L := n+1) (D := 2) (p := 2)
  exact ((hm n |>.div (Complex.continuous_ofReal.measurable.comp hZ)).sub measurable_const).norm

end PEPSProofs
