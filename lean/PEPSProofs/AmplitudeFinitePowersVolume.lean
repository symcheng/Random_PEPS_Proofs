import PEPSProofs.AmplitudeFinitePowersMoments

/-! The order h + 1 estimate gives uniform small purity on both volume scales in `amp:thm:finitepowers`. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Ω → ℝ} {C e : ℝ} {n D h : ℕ}

/-- The size dependent part of the log moment bound is C n / D^h.
The uniform remainder e also bounds the switched ratio. -/
def MomentEstimate (μ : Measure Ω) (P : Ω → ℝ) (n D h : ℕ) (C e : ℝ) : Prop :=
  ∃ Z, CorrectedMoments μ P Z (e + C * n / (D : ℝ) ^ h) e

theorem MomentEstimate.impurity (m : MomentEstimate μ P n D h C e) (he : e ≤ 1 / 2) :
    Real.exp (-3) / 4 * Real.exp (-(3 * C) * n / (D : ℝ) ^ h) ≤
      ∫ x, 1 - P x ∂μ := by
  obtain ⟨_, hm⟩ := m
  exact hm.exponential_lower (add_le_add_left (by linarith : e ≤ 1) _) he

theorem MomentEstimate.next_order (m : MomentEstimate μ P n D (h + 1) C e)
    (he : 0 ≤ e) (he' : e ≤ 1) (hc : 0 ≤ C) (hD : 0 < D) (hn : n ≤ 4 * D ^ h) :
    (∫ x, P x ∂μ) ≤ 5 * e + 12 * C / D := by
  obtain ⟨_, hm⟩ := m
  have hn' : (n : ℝ) ≤ 4 * (D : ℝ) ^ h := by exact_mod_cast hn
  have ht : C * n / (D : ℝ) ^ (h + 1) ≤ 4 * C / D := by
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' hc)
      (show 0 ≤ (D : ℝ) by positivity) using 1
    ring
  refine (hm.purity_upper (by positivity) he he').trans ?_
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem diamond_volume {r : ℕ} (hr : 1 ≤ r) (hbound : r ^ 2 ≤ D ^ h) :
    2 * r * (r + 1) ≤ 4 * D ^ h := by
  nlinarith [Nat.mul_le_mul_left r hr]

/-- A single threshold works uniformly over system sizes, distances and
both domains. The underlying probability spaces may vary with all parameters. -/
theorem uniform_purity_of_moments (h : ℕ) {err : ℕ → ℝ}
    (hc : 0 ≤ C) (he : ∀ᶠ D in atTop, 0 ≤ err D) (ht : Tendsto err atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (n : ℕ), n ≤ 4 * D ^ h →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → ℝ),
        MomentEstimate μ P n D (h + 1) C (err D) → (∫ x, P x ∂μ) < ε := by
  have hlim : Tendsto (fun D : ℕ ↦ 5 * err D + 12 * C / (D : ℝ)) atTop (𝓝 0) := by
    simpa using (ht.const_mul 5).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
        (a := 12 * C))
  filter_upwards [hlim.eventually (gt_mem_nhds hε), he,
    ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℕ)]
    with D hd heD he1 hD
  intro n hn Ω _ μ _ P hm
  exact (hm.next_order heD he1.le hc hD hn).trans_lt hd

end PEPSProofs.AmplitudeFinitePowers
