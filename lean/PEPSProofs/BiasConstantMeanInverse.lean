import PEPSProofs.BiasConstantInverseIntegral
import PEPSProofs.BiasConstantLaplace
import PEPSProofs.BiasConstantMixture
import PEPSProofs.BiasConstantSeriesMax

/-! The scalar inverse moment and its application to deletion on the
original torus in `bias:lem:meaninverse`, for the exponent q = 3/2. -/

open MeasureTheory QICLean.ComplexGaussian
open scoped ENNReal

noncomputable section

namespace PEPSProofs.BiasConstant

private theorem scalar_lintegral {ρ : ℝ} (hρ : 0 < ρ)
    (hmax : ∀ {x : ℝ}, 0 < x → ∀ N : ℕ, Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) *
      Real.exp (-x) * (∑ n ∈ Finset.range N, coeff n * x ^ n) ≤ 1.368) :
    (∫⁻ z, ENNReal.ofReal (inversePower (scaledPair ρ z)) ∂law (Fin 2)) ≤
      ENNReal.ofReal 1.368 := by
  have hm : Measurable (fun z ↦ scalarDenom (scaledPair ρ z)) := by
    simp only [scalarDenom, scaledPair, coordinate_apply]
    fun_prop
  have hx : 0 < (ρ ^ 2)⁻¹ := by positivity
  refine (inverse_integral _ _ hm (scalarDenom_pos ρ)).le.trans ?_
  refine le_trans (le_of_eq ?_) (mixture_bound hx (hmax hx))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [scalar_laplace ρ t (Set.mem_Ioi.mp ht).le, div_inv_eq_mul]

private theorem scalarMoment_of_series
    (hmax : ∀ {x : ℝ}, 0 < x → ∀ N : ℕ, Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) *
      Real.exp (-x) * (∑ n ∈ Finset.range N, coeff n * x ^ n) ≤ 1.368) : ScalarMoment := by
  intro ρ hρ
  rcases hρ.eq_or_lt with h | h
  · subst ρ
    norm_num [Function.comp_def, scaledPair, inversePower, scalarDenom]
  have hl := scalar_lintegral h hmax
  have hm : Measurable (inversePower ∘ scaledPair ρ) := by
    simp only [Function.comp_def, inversePower, scalarDenom, scaledPair, coordinate_apply]
    fun_prop
  have hn : 0 ≤ᵐ[law (Fin 2)] inversePower ∘ scaledPair ρ := by
    filter_upwards [scalarDenom_pos ρ] with z hz
    exact Real.rpow_nonneg (div_nonneg zero_le_one hz.le) _
  have hi : Integrable (inversePower ∘ scaledPair ρ) (law (Fin 2)) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2
      (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  have hu := (ofReal_integral_eq_lintegral_ofReal hi hn).le.trans hl
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hu

/-- Uniform over all noise scales, including the degenerate case ρ = 0. -/
theorem scalarMoment : ScalarMoment := by
  exact scalarMoment_of_series series_max

/-- Integrated form of `bias:eq:meandeletion` for every W ⊆ A. This
bound requires a nonzero mean but no lower bound on the bias ratio. -/
theorem meanDeletionMoment {L : ℕ} [NeZero L] {μ : ℂ} {σ : ℝ}
    (hμ : μ ≠ 0) (hσ : 0 < σ) :
    DeletionMoment (nativeTorusLaw L 2 2) (meanBackground μ σ) := by
  exact deletionMoment_of_scalar scalarMoment hμ hσ

end PEPSProofs.BiasConstant
