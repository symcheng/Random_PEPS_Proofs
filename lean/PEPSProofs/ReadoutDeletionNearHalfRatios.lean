import PEPSProofs.ReadoutDeletionNearHalfComparison
import PEPSProofs.ReadoutDeletionSupport

/-! Replace the ball denominator's interior readout effects by traces,
while keeping the original exterior record. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

def traceReadoutOn (W : Finset V) (h : V → Option (Fin 2)) (v : V) : Option (Fin 2) :=
  if v ∈ W then none else h v

private theorem contraction_traceReadoutOn_eq (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (U W : Finset V) (hDisj : Disjoint U W) :
    contraction A q (traceReadoutOn W h) U = contraction A q h U := by
  unfold contraction contractWeights
  congr 1
  funext v
  by_cases hv : v ∈ U
  · have hW : v ∉ W := Finset.disjoint_left.mp hDisj hv
    simp [weightedOperators, hv, weightedGram, effectWeight, traceReadoutOn, hW]
  · simp [weightedOperators, hv]

theorem deletionForwardRatio_outside (q : ℝ) (h : V → Option (Fin 2)) (U T C : Finset V)
    (hU : Disjoint U C) (hT : Disjoint T C) :
    deletionExteriorWeight D C (deletionForwardRatio (G := G) q h U T) := by
  intro x y hxy
  have hUx := deletionContraction_congr q h U (fun v hv ↦ hxy v (Finset.disjoint_left.mp hU hv))
  have hTx := deletionContraction_congr q h T (fun v hv ↦ hxy v (Finset.disjoint_left.mp hT hv))
  simp only [deletionForwardRatio, hUx, hTx]

theorem deletionForwardRatio_mul_ae {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) (U M T : Finset V) :
    ∀ᵐ x ∂gaussianGraphLaw G D 2,
      deletionForwardRatio q h U T x =
        deletionForwardRatio q h U M x * deletionForwardRatio q h M T x := by
  filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD] with x hp
  unfold deletionForwardRatio deletionContraction
  rw [← ENNReal.ofReal_mul (div_nonneg (hp h M).le (hp h U).le)]
  congr 1
  field_simp [(hp h M).ne']

/-- The original ball ratio is bounded by the interior-traced one
times the sharp binary-effect comparison factor. -/
theorem deletionForwardRatio_traceReadoutOn_le_ae {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hD : D ≠ 0) (h : V → Option (Fin 2)) (U T W : Finset V) (hDisj : Disjoint T W) :
    ∀ᵐ x ∂gaussianGraphLaw G D 2,
      deletionForwardRatio q h U T x ≤
        ENNReal.ofReal (((2 * q) ^ (W ∩ U).card)⁻¹) *
          deletionForwardRatio q (traceReadoutOn W h) U T x := by
  filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq (by linarith : q < 1) hD] with x hp
  let A := gaussianGraphRows x
  let c := (2 * q) ^ (W ∩ U).card
  have hc : 0 < c := by dsimp only [c]; positivity
  have hLower := contraction_forget_readouts_lower A hq.le hq₁ h W U
  change c * contraction A q (traceReadoutOn W h) U ≤ contraction A q h U at hLower
  unfold deletionForwardRatio deletionContraction
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    contraction_traceReadoutOn_eq _ _ _ _ _ hDisj, inv_mul_eq_div, div_div,
    mul_comm (contraction A q (traceReadoutOn W h) U) c]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left (hp h T).le (mul_pos hc (hp (traceReadoutOn W h) U)) hLower)

/-- The actual sharp, resummed activity is the product of the original
exterior density, the support observable, and the two native ratios. -/
theorem deletionSharpContribution_eq_ae {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (h : V → Option (Fin 2)) (B S : Finset V) (v : V) (a : Fin 2) :
    ∀ᵐ x ∂gaussianGraphLaw G D 2,
      ENNReal.ofReal (sharpExteriorContribution (gaussianGraphRows x) q h B S v a) =
        deletionExteriorHistoryDensity q h S x * (deletionSharpActivity q h B S v a x *
          (deletionForwardRatio q (fun _ ↦ none) Finset.univ (componentExterior G S) x *
            deletionForwardRatio q h B (B ∩ componentExterior G S) x)) := by
  filter_upwards [gaussianGraph_contraction_ae_pos (G := G) hq hq₁ hD] with x hp
  unfold sharpExteriorContribution deletionExteriorHistoryDensity deletionSharpActivity deletionForwardRatio
  have hW : 0 ≤ exteriorHistoryDensity (gaussianGraphRows x) q h S := by
    unfold exteriorHistoryDensity
    exact div_nonneg (hp _ _).le (hp _ _).le
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hW,
    ENNReal.ofReal_mul (div_nonneg (hp (fun _ ↦ none) (componentExterior G S)).le (hp _ _).le)]
  ac_rfl

end PEPSProofs.ReadoutBorn
