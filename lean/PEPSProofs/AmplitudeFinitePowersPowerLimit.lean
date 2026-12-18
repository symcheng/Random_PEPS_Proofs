import PEPSProofs.AmplitudeFinitePowersReadMoment

/-! Uniform original-law limits on polynomial volumes, for arbitrary fixed order. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PEPSProofs.AmplitudeFinitePowers

open TNLean.PEPS (TorusVertex torusGraph)
open Domain

def powerDeviation (h D : ℕ) :=
  (4 * (windowSize (h + 1) : ℝ) + 1) * Real.sqrt (D : ℝ)⁻¹ +
    4 * boxCost (windowSize (h + 1)) * (D : ℝ)⁻¹

theorem powerDeviation_vanish (h : ℕ) : Tendsto (powerDeviation h) atTop (𝓝 0) := by
  unfold powerDeviation
  simpa using ((inverse_dimension.sqrt.const_mul (4 * (windowSize (h + 1) : ℝ) + 1)).add
    (inverse_dimension.const_mul (4 * boxCost (windowSize (h + 1)))))

theorem Domain.power_bound {h L D : ℕ} [NeZero L] [Fact (1 < L)] [NeZero D]
    (t : Domain L) (hn : t.size ≤ 4 * D ^ h) :
    (∫ x, t.P D x ∂law L D) ≤ 2 * (powerDeviation h D + Real.sqrt (powerDeviation h D * 24)) := by
  rw [integral_congr_ae t.cavity]
  apply mean_cavity_of_deviation t.root_inactive
  refine (t.deviation_bound (h + 1)).trans (add_le_add le_rfl ?_)
  have hb : (t.size : ℝ) ≤ 4 * (D : ℝ) ^ h := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right hb (mul_nonneg (boxCost_nonneg _) (by positivity))).trans_eq ?_
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  rw [pow_succ, inv_pow]
  field_simp

def powerMajorant (h : ℕ) : PurityMajorant (fun D ↦ 4 * D ^ h) where
  err D := 2 * (powerDeviation h D + Real.sqrt (powerDeviation h D * 24))
  nonneg D := by
    have hc := boxCost_nonneg (windowSize (h + 1))
    unfold powerDeviation
    positivity
  vanish := by
    have hz := powerDeviation_vanish h
    simpa using (hz.add (hz.mul_const 24).sqrt).const_mul 2
  bound _ _ _ _ _ t hn := t.power_bound hn

/-- All the constant bounds and uniform limits in amp:thm:finitepowers.
The unrestricted-volume exponential inequality is a separate assertion. -/
theorem finite_powers_limits (h : ℕ) :
    (∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ v w : TorusVertex L L, 6 ≤ L → v ≠ w → ¬ (torusGraph L L).Adj v w → L ^ 2 ≤ D ^ h →
        1 < ∫ x, pairError v w x ∂law L D) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → r ^ 2 ≤ D ^ h →
        1 < (∫ x, lastError r x ∂law L D) ∧ 1 / 4 < signedGap L D r)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ (L : ℕ) [NeZero L] [Fact (1 < L)],
      (∀ t : Domain L, t.size ≤ D ^ h →
        (0 ≤ (∫ x, t.P D x ∂law L D) ∧ (∫ x, t.P D x ∂law L D) < ε) ∧
        2 - ε < (∫ x, t.error D x ∂law L D) ∧ (∫ x, t.error D x ∂law L D) ≤ 2) ∧
      (∀ r : ℕ, 1 ≤ r → 4 * r < L → 2 * r * (r + 1) ≤ D ^ h →
        |signedGap L D r - Real.eulerMascheroniConstant| < ε) := by
  have hm := powerMajorant h
  refine ⟨hm.positive, ?_⟩
  intro ε hε
  filter_upwards [hm.uniform hε, hm.signed_uniform hε] with D h₁ h₂
  exact fun L _ _ ↦ ⟨fun t hn ↦ h₁ L t (by omega),
    fun r hr hfit hn ↦ h₂ L r hr hfit (by omega)⟩

end PEPSProofs.AmplitudeFinitePowers
