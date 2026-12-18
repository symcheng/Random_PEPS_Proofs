import PEPSProofs.ReadoutResummedError

/-! The exterior history factor left over after the root resummation.
The pointwise average is one on the original Gaussian law. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The exterior history density in the readout locality proof. -/
def exteriorHistoryDensity (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2)) (S : Finset V) : ℝ :=
  contraction A q h (componentExterior G S) / contraction A q (fun _ ↦ none) (componentExterior G S)

private theorem contraction_congr_region (A A' : SiteRows G D 2) (q : ℝ)
    (h h' : V → Option (Fin 2)) (U : Finset V) (hA : ∀ v ∈ U, A v = A' v)
    (hh : ∀ v ∈ U, h v = h' v) : contraction A q h U = contraction A' q h' U := by
  unfold contraction contractWeights
  congr 1
  funext v
  by_cases hv : v ∈ U
  · simp [weightedOperators, hv, weightedGram, hA v hv, effectWeight, hh v hv]
  · simp [weightedOperators, hv]

/-- The exterior factor only sees tensors and reported values outside the
closed neighborhood of the root activity. -/
theorem exteriorHistoryDensity_congr (A A' : SiteRows G D 2) (q : ℝ)
    (h h' : V → Option (Fin 2)) (S : Finset V) (hA : ∀ v ∈ componentExterior G S, A v = A' v)
    (hh : ∀ v ∈ componentExterior G S, h v = h' v) :
    exteriorHistoryDensity A q h S = exteriorHistoryDensity A' q h' S := by
  unfold exteriorHistoryDensity
  rw [contraction_congr_region A A' q h h' _ hA hh,
    contraction_congr_region A A' q (fun _ ↦ none) (fun _ ↦ none) _ hA (fun _ _ ↦ rfl)]

theorem sum_exteriorHistoryDensity (A : SiteRows G D 2) (q : ℝ) (H S : Finset V)
    (h_pos : contraction A q (fun _ ↦ none) (componentExterior G S) ≠ 0) :
    (∑ h : H → Fin 2, exteriorHistoryDensity A q (history H h) S) / (2 : ℝ) ^ H.card = 1 :=
  exterior_history_average A q H (componentExterior G S) h_pos

/-- On the common Gaussian draw the identity holds simultaneously for all
root supports and all choices of history sites. -/
theorem gaussianGraph_exteriorHistoryDensity_ae_average (q : ℝ) (hD : D ≠ 0) :
    ∀ᵐ x ∂gaussianGraphLaw G D 2, ∀ H S : Finset V,
      (∑ h : H → Fin 2, exteriorHistoryDensity (gaussianGraphRows x) q (history H h) S) /
        (2 : ℝ) ^ H.card = 1 := by
  filter_upwards [gaussianGraph_partialContraction_ae_pos (G := G) hD (by decide : 1 < 2)] with x hx H S
  apply sum_exteriorHistoryDensity
  rw [contraction_empty_history]
  exact (hx _).ne'

/-- Dividing the resummed determinant by the two true-history denominators
leaves the exterior density and the two cavity ratios in the manuscript. -/
theorem resummedActivity_eq_exteriorDensity_ratios (A : SiteRows G D 2) (q : ℝ)
    (h : V → Option (Fin 2)) (B : Finset V) (v : V) (a : Fin 2)
    (h_pos : ∀ S ∈ exteriorRootComponents G B v,
      contraction A q (fun _ ↦ none) (componentExterior G S) ≠ 0) :
    resummedActivity A q h B v a / (contraction A q (fun _ ↦ none) Finset.univ * contraction A q h B) =
    ∑ S ∈ exteriorRootComponents G B v,
      rootActivity A q h B S v a * (exteriorHistoryDensity A q h S *
        ((contraction A q (fun _ ↦ none) (componentExterior G S) /
          contraction A q (fun _ ↦ none) Finset.univ) *
        (contraction A q h (B ∩ componentExterior G S) / contraction A q h B))) := by
  unfold resummedActivity
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  unfold exteriorHistoryDensity
  let U := componentExterior G S
  change rootActivity A q h B S v a * (contraction A q h U * contraction A q h (B ∩ U)) / _ = _
  have hc : contraction A q h U / contraction A q (fun _ ↦ none) U * contraction A q (fun _ ↦ none) U =
      contraction A q h U := div_mul_cancel₀ _ (h_pos S hS)
  rw [div_mul_div_comm]
  conv_rhs => rw [show (contraction A q h U / contraction A q (fun _ ↦ none) U) *
      (contraction A q (fun _ ↦ none) U * contraction A q h (B ∩ U) /
        (contraction A q (fun _ ↦ none) Finset.univ * contraction A q h B)) =
      ((contraction A q h U / contraction A q (fun _ ↦ none) U) * contraction A q (fun _ ↦ none) U) *
        contraction A q h (B ∩ U) / (contraction A q (fun _ ↦ none) Finset.univ * contraction A q h B) by ring,
    hc]
  ring

end PEPSProofs.ReadoutBorn
