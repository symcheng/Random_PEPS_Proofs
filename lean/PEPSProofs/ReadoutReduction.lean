import PEPSProofs.ReadoutConnected
import PEPSProofs.ReadoutSupportSize

/-! The actual one-step readout error reduced to connected activities on
the common Gaussian draw. -/

open ManyBody (Edge)
open MeasureTheory
open TNLean.PEPS (TorusVertex torusGraph)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The support sum after cancelling terms with an interior root component. -/
def exteriorActivity (A : SiteRows G D 2) (q : ℝ) (h : V → Option (Fin 2))
    (B : Finset V) (v : V) (a : Fin 2) : ℂ :=
  let M := weightedOperators A (effectWeight q h) Finset.univ
  let K := weightedGram A (fun _ ↦ flipWeight q a) v
  ∑ T ∈ ((Finset.univ.erase v).powerset.filter (fun T ↦ ¬replicaRootComponent G T v ⊆ B)),
    replicaContraction (replicaActivity M B T v K)

/-- The true-history expected conditional error written in terms of the
finite connected activity and the two original positive denominators. -/
def stepErrorFromActivities (A : SiteRows G D 2) (q : ℝ) (H : Finset V) (B : Finset V) (v : V) : ℝ :=
  ∑ h : H → Fin 2, (∑ a : Fin 2,
    |(exteriorActivity A q (history H h) B v a).re| / ((D : ℝ) ^ Fintype.card (Edge G)) ^ 2 /
      ((2 : ℝ) ^ (H.card + 1) * contraction A q (fun _ ↦ none) Finset.univ * contraction A q (history H h) B)) / 2

theorem stepError_eq_stepErrorFromActivities (A : SiteRows G D 2) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : D ≠ 0) (H : Finset V) (B : Finset V) (v : V)
    (hv : v ∈ B) (h_pos : ∀ (h : V → Option (Fin 2)) (U : Finset V), 0 < contraction A q h U) :
    stepError A q H B v = stepErrorFromActivities A q H B v := by
  simp only [stepError, totalVariation, stepErrorFromActivities, ← mul_div_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ congrArg (· / 2) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [weighted_conditionalReport_difference A hq hq₁ hD H h v a B
    (h_pos _ _) (h_pos _ _) (h_pos _ _)]
  rw [contraction_determinant_eq_exterior_sum A hq hq₁ _ _ v hv a,
    abs_div, abs_of_nonneg (sq_nonneg ((D : ℝ) ^ Fintype.card (Edge G))), exteriorActivity]

/-- No change of probability law is made in the reduction to the connected
activities. -/
theorem torusStepError_eq_integral_stepErrorFromActivities {L : ℕ} [NeZero L] [Fact (1 < L)]
    (D : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hD : D ≠ 0)
    (H : Finset (TorusVertex L L)) (v : TorusVertex L L) (R : ℕ) :
    torusStepError D q H v R = ∫ z, stepErrorFromActivities (gaussianGraphRows z) q H (torusPrefixBall v R) v ∂
      gaussianGraphLaw (torusGraph L L) D 2 := by
  unfold torusStepError
  apply integral_congr_ae
  have hv : v ∈ torusPrefixBall v R := by simp [torusPrefixBall]
  filter_upwards [gaussianGraph_contraction_ae_pos (G := torusGraph L L) hq hq₁ hD] with z hz
  exact stepError_eq_stepErrorFromActivities (gaussianGraphRows z) hq.le hq₁.le hD H _ v hv hz

end PEPSProofs.ReadoutBorn
