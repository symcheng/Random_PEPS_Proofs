import PEPSProofs.CheckerboardSevenOpenCanonical
import PEPSProofs.ReadoutHistory

/-! Two actual sharp moments on the same segment, with all earlier labels kept closed. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS (IncidentEdge)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {C : Finset V}

def earlier (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V) :
    Finset (seedCut (G := G) (W \ T)).BoundaryEdge :=
  Finset.univ.filter fun e ↦ ((seedCut (G := G) (W \ T)).exposedEndpoint e).val ∈ T

theorem earlier_closed {T W U : Finset V} (ht : Disjoint U T) :
    Closed (earlier G T W) U := by
  intro e he v hv
  have h := (Finset.mem_filter.mp he).2
  rw [exposedEndpoint_eq_of_incident _ v e hv] at h
  exact fun hu ↦ Finset.disjoint_left.mp ht hu h

attribute [local instance] closedLabels openLabels labelPair labelOutput

/-- A single unconditional scalar integral. The closed edges end at earlier vertices
in T. All other boundary labels are fixed at zero. -/
def charge (G : SimpleGraph V) [DecidableRel G.Adj] (T W : Finset V)
    (h : V → Option (Fin 2)) (U : Finset V) : ℝ≥0∞ :=
  columnMoment (gaussianGraphLaw G 7 2)
    (testKernel (earlier G T W) 7 (effectWeight 0 h) U) (8 / 3) (fun _ ↦ 0)

theorem piece_charge (T W : Finset V) (h : V → Option (Fin 2)) (U : Finset V)
    (ht : Disjoint U T) :
    ReadoutCutRatioMoment (G := G) (D := 7) (W \ T) 0 h U (U \ (W \ T)) (8 / 3)
      (charge G T W h U) := by
  exact ratio_of_zero (earlier G T W) le_rfl zero_le_one (earlier_closed ht)
    (by norm_num) le_rfl

theorem mixed_charge {T W : Finset V} (ht : T ⊆ W)
    (H : Finset V) (y : H → Fin 2) (B : Finset V) :
    ReadoutCutRatioMoment (G := G) (D := 7) (W \ T) 0 (history H y)
      (B ∩ (Finset.univ \ T)) (B ∩ (Finset.univ \ W)) (8 / 3)
      (charge G T W (history H y) (B ∩ (Finset.univ \ T))) := by
  have he : B ∩ (Finset.univ \ W) = (B ∩ (Finset.univ \ T)) \ (W \ T) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_inter, true_and]
    have hv : v ∈ T → v ∈ W := fun h ↦ ht h
    tauto
  rw [he]
  exact piece_charge T W _ _ (Finset.sdiff_disjoint.mono_left Finset.inter_subset_right)

theorem traced_charge {T W : Finset V} (ht : T ⊆ W) :
    ReadoutCutRatioMoment (G := G) (D := 7) (W \ T) 0 (fun _ ↦ none)
      (Finset.univ \ T) (Finset.univ \ W) (8 / 3)
      (charge G T W (fun _ ↦ none) (Finset.univ \ T)) := by
  have he : Finset.univ \ W = (Finset.univ \ T) \ (W \ T) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hv : v ∈ T → v ∈ W := fun h ↦ ht h
    tauto
  rw [he]
  exact piece_charge T W _ _ Finset.sdiff_disjoint

end PEPSProofs.ReadoutBorn.SevenBoundary
