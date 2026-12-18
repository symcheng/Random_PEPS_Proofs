import PEPSProofs.ProjectedFillLaw
import TNLean.PEPS.Examples.HoneycombCluster

/-! Uniform inverse-moment constants for a fixed support on a four-regular graph. -/

open MeasureTheory
open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)

namespace PEPSProofs.FrontierFive.Cut

noncomputable def readoutHalfBound (D p : ℕ) : ℝ :=
  max 1 (max (((p : ℝ)⁻¹) ^ (-(1 / 2) : ℝ) * gaussianHalfBound (D ^ 4) 1)
    (gaussianHalfBound (D ^ 4) p))

theorem one_le_readoutHalfBound (D p : ℕ) : 1 ≤ readoutHalfBound D p :=
  le_max_left _ _

noncomputable def fiveReadoutHalfBound (p : ℕ) : ℝ := readoutHalfBound 5 p

theorem one_le_fiveReadoutHalfBound (p : ℕ) : 1 ≤ fiveReadoutHalfBound p :=
  one_le_readoutHalfBound 5 p

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem projectedGaussianFreshHalfBound_le (c : Cut G) (D p : ℕ) (v : V)
    (hv : G.degree v = 4) : c.projectedGaussianFreshHalfBound D p v ≤ readoutHalfBound D p := by
  have hcard : Fintype.card (IncidentEdge G v) = 4 := by
    rw [Fintype.card_congr (incidentEdgeEquivNeighborFinset G v), Fintype.card_coe]
    exact hv
  have hsite : Fintype.card (SiteIndex G D v) = D ^ 4 := by
    change Fintype.card (IncidentEdge G v → Fin D) = _
    norm_num [Fintype.card_fun, hcard]
  unfold projectedGaussianFreshHalfBound readoutHalfBound
  dsimp only
  rw [hsite]
  split
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem projectedGaussianFreshHalfBound_le_five (c : Cut G) (p : ℕ) (v : V)
    (hv : G.degree v = 4) : c.projectedGaussianFreshHalfBound 5 p v ≤ fiveReadoutHalfBound p :=
  c.projectedGaussianFreshHalfBound_le 5 p v hv

theorem projectedGaussianFreshHalfBound_prod_le (c : Cut G) (D p : ℕ)
    (hdegree : ∀ v, G.degree v = 4) (X : Finset V) {m : ℕ} (hm : X.card ≤ m) :
    (∏ v ∈ X, c.projectedGaussianFreshHalfBound D p v) ≤ readoutHalfBound D p ^ m := by
  calc
    _ ≤ ∏ _v ∈ X, readoutHalfBound D p := Finset.prod_le_prod₀
      (fun v _ ↦ c.projectedGaussianFreshHalfBound_nonneg D p v)
      (fun v _ ↦ c.projectedGaussianFreshHalfBound_le D p v (hdegree v))
    _ = readoutHalfBound D p ^ X.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (one_le_readoutHalfBound D p) hm

theorem projectedGaussianFreshHalfBound_prod_le_five (c : Cut G) (p : ℕ)
    (hdegree : ∀ v, G.degree v = 4) (X : Finset V) {m : ℕ} (hm : X.card ≤ m) :
    (∏ v ∈ X, c.projectedGaussianFreshHalfBound 5 p v) ≤ fiveReadoutHalfBound p ^ m :=
  c.projectedGaussianFreshHalfBound_prod_le 5 p hdegree X hm

end PEPSProofs.FrontierFive.Cut
