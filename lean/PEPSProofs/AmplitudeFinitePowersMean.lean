import PEPSProofs.AmplitudeFinitePowersVolume
import PEPSProofs.FrontierReadout

/-! From small original-law purity to mean trace-norm error near two. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P G : Ω → ℝ} {C e : ℝ} {n D h : ℕ}

/-- Both trace errors satisfy these bounds, with different choices of purity. -/
structure TraceEstimate (μ : Measure Ω) (P G : Ω → ℝ) : Prop where
  measurable : AEStronglyMeasurable G μ
  range : ∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 2
  lower : ∀ᵐ x ∂μ, 2 * (1 - Real.sqrt (P x)) ≤ G x

theorem TraceEstimate.integrable (t : TraceEstimate μ P G) : Integrable G μ := by
  refine (integrable_const (2 : ℝ)).mono' t.measurable ?_
  filter_upwards [t.range] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2

theorem TraceEstimate.mean (t : TraceEstimate μ P G)
    (hi : Integrable P μ) (hp : ∀ᵐ x ∂μ, 0 ≤ P x) :
    2 * (1 - Real.sqrt (∫ x, P x ∂μ)) ≤ (∫ x, G x ∂μ) ∧ (∫ x, G x ∂μ) ≤ 2 := by
  have hs : (fun x ↦ ‖Real.sqrt (P x)‖ ^ 2) =ᵐ[μ] P := by
    filter_upwards [hp] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  obtain ⟨hI, hM⟩ := integral_norm_le_sqrt_second_moment μ (fun x ↦ Real.sqrt (P x))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable) (hi.congr hs.symm)
  rw [integral_congr_ae hs] at hM
  have hb := integral_mono_ae (((integrable_const (1 : ℝ)).sub hI).const_mul 2) t.integrable
    (t.lower.mono fun x hx ↦ by simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hx)
  simp only [Pi.sub_apply, integral_const_mul, integral_sub (integrable_const _) hI] at hb
  have hu := integral_mono_ae t.integrable (integrable_const (2 : ℝ)) (t.range.mono fun _ hx ↦ hx.2)
  simp only [integral_const, probReal_univ, one_smul] at hu hb
  exact ⟨le_trans (by linarith only [hM]) hb, hu⟩

theorem MomentEstimate.trace_lower (m : MomentEstimate μ P n D h C e) (he : e ≤ 1 / 2)
    (t : TraceEstimate μ P G) :
    Real.exp (-3) / 4 * Real.exp (-(3 * C) * n / (D : ℝ) ^ h) ≤ ∫ x, G x ∂μ := by
  refine (m.impurity he).trans ?_
  obtain ⟨_, hm⟩ := m
  refine integral_mono_ae ((integrable_const _).sub hm.purity_integrable) t.integrable ?_
  filter_upwards [hm.purity_range, t.lower] with x hx hg
  nlinarith [Real.sq_sqrt hx.1, sq_nonneg (1 - Real.sqrt (P x))]

theorem uniform_trace_of_moments (h : ℕ) {err : ℕ → ℝ}
    (hc : 0 ≤ C) (he : ∀ᶠ D in atTop, 0 ≤ err D) (ht : Tendsto err atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (n : ℕ), n ≤ 4 * D ^ h →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (P G : Ω → ℝ),
        MomentEstimate μ P n D (h + 1) C (err D) → TraceEstimate μ P G →
          2 - ε < (∫ x, G x ∂μ) ∧ (∫ x, G x ∂μ) ≤ 2 := by
  have hε' : 0 < ε / 2 := by positivity
  filter_upwards [uniform_purity_of_moments.{u} h hc he ht (pow_pos hε' 2)] with D hd
  intro n hn Ω _ μ _ P G m t
  have hs := (Real.sqrt_lt' hε').mpr (hd n hn μ P m)
  obtain ⟨_, hm⟩ := m
  obtain ⟨hl, hu⟩ := t.mean hm.purity_integrable (hm.purity_range.mono fun _ hx ↦ hx.1)
  exact ⟨lt_of_lt_of_le (by linarith only [hs]) hl, hu⟩

end PEPSProofs.AmplitudeFinitePowers
