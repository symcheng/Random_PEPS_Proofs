import PEPSProofs.ReadoutDeletionSeedWeight
import PEPSProofs.ReadoutExteriorDensity

/-! The actual resummed exterior density stays outside both deletion
orders. Its true history average has unit mass. -/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

def deletionExteriorHistoryDensity (q : ℝ) (h : V → Option (Fin 2)) (S : Finset V)
    (x : gaussianGraphSamples G D 2) : ℝ≥0∞ :=
  ENNReal.ofReal (exteriorHistoryDensity (gaussianGraphRows x) q h S)

theorem deletionExteriorHistoryDensity_measurable (q : ℝ) (h : V → Option (Fin 2)) (S : Finset V) :
    Measurable (deletionExteriorHistoryDensity (G := G) (D := D) q h S) :=
  ((deletionContraction_measurable q h (componentExterior G S)).div
    (deletionContraction_measurable q (fun _ ↦ none) (componentExterior G S))).ennreal_ofReal

theorem deletionExteriorHistoryDensity_outside (q : ℝ) (h : V → Option (Fin 2)) (S T : Finset V)
    (hDisj : Disjoint T (componentExterior G S)) :
    deletionExteriorWeight D T (deletionExteriorHistoryDensity (G := G) q h S) := by
  intro x y hxy
  have ha (v : V) (hv : v ∈ componentExterior G S) :
      gaussianGraphRows x v = gaussianGraphRows y v := by
    have hnv : v ∉ T := fun hvT ↦ Finset.disjoint_left.mp hDisj hvT hv
    funext s i
    simp only [gaussianGraphRows, hxy v hnv]
  exact congrArg ENNReal.ofReal (exteriorHistoryDensity_congr (gaussianGraphRows x)
    (gaussianGraphRows y) q h h S ha (fun _ _ ↦ rfl))

theorem deletionExteriorHistoryDensity_sum_integrals {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hD : D ≠ 0) (H S : Finset V) :
    (∑ h : H → Fin 2,
      ∫⁻ x, deletionExteriorHistoryDensity q (history H h) S x ∂gaussianGraphLaw G D 2) =
      ENNReal.ofReal ((2 : ℝ) ^ H.card) := by
  classical
  let μ := gaussianGraphLaw G D 2
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (gaussianGraphLaw G D 2))
  rw [← lintegral_finsetSum Finset.univ (fun h _ ↦ deletionExteriorHistoryDensity_measurable q (history H h) S)]
  have h_eq : (fun x : gaussianGraphSamples G D 2 ↦
      ∑ h : H → Fin 2, deletionExteriorHistoryDensity q (history H h) S x) =ᵐ[μ]
      (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ H.card)) := by
    filter_upwards [gaussianGraph_exteriorHistoryDensity_ae_average (G := G) (D := D) q hD] with x hx
    have hnn (h : H → Fin 2) : 0 ≤ exteriorHistoryDensity (gaussianGraphRows x) q (history H h) S := by
      unfold exteriorHistoryDensity
      exact div_nonneg (contraction_nonneg _ hq hq₁ _ _) (contraction_nonneg _ hq hq₁ _ _)
    change (∑ h : H → Fin 2, ENNReal.ofReal (exteriorHistoryDensity (gaussianGraphRows x) q (history H h) S)) = _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ ↦ hnn h)]
    congr 1
    have hden : ((2 : ℝ) ^ H.card) ≠ 0 := by positivity
    exact ((div_eq_iff hden).mp (hx H S)).trans (one_mul _)
  rw [lintegral_congr_ae h_eq, lintegral_const, measure_univ, mul_one]

/-- Both denominator moments of the native resummed exterior contribution.
The constants for the two orders are charged separately and both
estimates carry the same actual history density. -/
theorem readoutExterior_weighted_denominators {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (P : SeedGraphPath (G := G)) (n : ℕ)
    (h : V → Option (Fin 2)) (B S : Finset V)
    (tail : NativeDeletionPlan G (n + 1) ((Finset.univ : Finset V) \ P.sites) (componentExterior G S))
    (ball : NativeDeletionPlan G (n + 1) B (B ∩ componentExterior G S)) :
    let W := deletionExteriorHistoryDensity (G := G) (D := n + 1) q h S
    let μ := gaussianGraphLaw G (n + 1) 2
    (∫⁻ x, W x * deletionReciprocal q (fun _ ↦ none) Finset.univ (componentExterior G S) x ∂μ) ≤
      (nativePathConditionalCost (n + 1) * tail.cost (fun _ ↦ none)) * (∫⁻ x, W x ∂μ) ∧
    (∫⁻ x, W x * deletionReciprocal q h B (B ∩ componentExterior G S) x ∂μ) ≤
      ball.cost h * ∫⁻ x, W x ∂μ := by
  intro W μ
  have hW : Measurable W := deletionExteriorHistoryDensity_measurable q h S
  constructor
  · refine nativeSeedThenDeletion_weighted_bound hq hq₁ P n (Finset.subset_univ _) tail W hW ?_
    apply deletionExteriorHistoryDensity_outside
    exact Finset.sdiff_disjoint
  · refine nativeDeletionPlan_weighted_bound hq hq₁ (Nat.succ_ne_zero n) h ball W hW ?_
    apply deletionExteriorHistoryDensity_outside
    apply Finset.disjoint_left.mpr
    intro v hv hExt
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hExt⟩)

end PEPSProofs.ReadoutBorn
