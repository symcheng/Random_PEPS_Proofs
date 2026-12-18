import PEPSProofs.ReadoutDeletionExterior
import PEPSProofs.ReadoutDeletionHolder

/-! Combine the activity second moment with the two actual readout
denominator moments under the same exterior history density. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

def deletionForwardRatio (q : ℝ) (h : V → Option (Fin 2)) (U T : Finset V)
    (x : gaussianGraphSamples G D 2) : ℝ≥0∞ :=
  ENNReal.ofReal (deletionContraction q h T x / deletionContraction q h U x)

theorem deletionForwardRatio_measurable (q : ℝ) (h : V → Option (Fin 2)) (U T : Finset V) :
    Measurable (deletionForwardRatio (G := G) (D := D) q h U T) :=
  ((deletionContraction_measurable _ _ _).div (deletionContraction_measurable _ _ _)).ennreal_ofReal

theorem deletionForwardRatio_pow_eq_reciprocal_ae
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) (U T : Finset V) :
    (fun x ↦ deletionForwardRatio q h U T x ^ (4 : ℕ)) =ᵐ[gaussianGraphLaw G D 2]
      deletionReciprocal q h U T := by
  filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD] with x hx
  have hU : 0 < deletionContraction q h U x := hx h U
  have hT : 0 < deletionContraction q h T x := hx h T
  rw [deletionForwardRatio, deletionReciprocal, seedInverseFourth_eq_of_pos (div_pos hU hT),
    ← ENNReal.ofReal_pow (div_nonneg hT.le hU.le), inv_div]

/-- Conditional Cauchy–Schwarz for the actual resummed contribution after
the activity's second-moment bound is inserted. -/
theorem readoutExterior_joint_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (P : SeedGraphPath (G := G)) (n : ℕ) (h : V → Option (Fin 2)) (B S : Finset V)
    (tail : NativeDeletionPlan G (n + 1) ((Finset.univ : Finset V) \ P.sites) (componentExterior G S))
    (ball : NativeDeletionPlan G (n + 1) B (B ∩ componentExterior G S))
    (T : gaussianGraphSamples G (n + 1) 2 → ℝ≥0∞) (hT : Measurable T) (A : ℝ≥0∞)
    (hAct : (∫⁻ x, deletionExteriorHistoryDensity q h S x * T x ^ (2 : ℕ) ∂gaussianGraphLaw G (n + 1) 2) ≤
      A * ∫⁻ x, deletionExteriorHistoryDensity q h S x ∂gaussianGraphLaw G (n + 1) 2) :
    let μ := gaussianGraphLaw G (n + 1) 2
    let W := deletionExteriorHistoryDensity q h S
    let a := deletionForwardRatio q (fun _ ↦ none) Finset.univ (componentExterior G S)
    let b := deletionForwardRatio q h B (B ∩ componentExterior G S)
    let C := nativePathConditionalCost (n + 1) * tail.cost (fun _ ↦ none)
    let D' := ball.cost h
    (∫⁻ x, W x * (T x * (a x * b x)) ∂μ) ≤
      (A ^ (1 / 2 : ℝ) * (C ^ (1 / 2 : ℝ) * D' ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) * (∫⁻ x, W x ∂μ) := by
  intro μ W a b C D'
  obtain ⟨hC, hD⟩ := readoutExterior_weighted_denominators hq hq₁ P n h B S tail ball
  have ha : (∫⁻ x, W x * a x ^ (4 : ℕ) ∂μ) ≤ C * ∫⁻ x, W x ∂μ := by
    refine (lintegral_congr_ae ?_).trans_le hC
    filter_upwards [deletionForwardRatio_pow_eq_reciprocal_ae (G := G) hq hq₁
      (Nat.succ_ne_zero n) (fun _ ↦ none) Finset.univ (componentExterior G S)] with x hx
    exact congrArg (W x * ·) hx
  have hb : (∫⁻ x, W x * b x ^ (4 : ℕ) ∂μ) ≤ D' * ∫⁻ x, W x ∂μ := by
    refine (lintegral_congr_ae ?_).trans_le hD
    filter_upwards [deletionForwardRatio_pow_eq_reciprocal_ae (G := G) hq hq₁
      (Nat.succ_ne_zero n) h B (B ∩ componentExterior G S)] with x hx
    exact congrArg (W x * ·) hx
  exact readoutExterior_holder μ W T a b (deletionExteriorHistoryDensity_measurable _ _ _) hT
    (deletionForwardRatio_measurable _ _ _ _) (deletionForwardRatio_measurable _ _ _ _) A C D'
    (∫⁻ x, W x ∂μ) hAct ha hb

end PEPSProofs.ReadoutBorn
