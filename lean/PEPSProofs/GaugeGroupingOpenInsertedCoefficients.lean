import PEPSProofs.GaugeGroupingInsertedGluing
import PEPSProofs.GaugeGroupingStripComposition

/-! Locality of inserted coefficients and propagation of a vanishing boundary through a split. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {V X : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [Fintype X] [DecidableEq X]

private abbrev Sites (R : Finset V) := {v : V // v ∈ R}
private abbrev Internal (R : Finset V) := {e : Edge Γ // e.1.1 ∈ R ∧ e.1.2 ∈ R}
private abbrev Boundary (R : Finset V) := {e : Edge Γ // IsRegionBoundaryEdge R e}

omit [DecidableEq X] in
/-- Only the native tensors at sites of the region enter the inserted contraction. -/
theorem graphOpenInsertedRegion_congr_site {P : V → Type*}
    (R : Finset V) (K : Internal (Γ := Γ) R → Matrix X X ℂ)
    {A A' : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ}
    (θ : Boundary (Γ := Γ) R → X) (σ : (v : Sites R) → P v.val)
    (hA : ∀ v ∈ R, A v = A' v) :
    graphOpenInsertedRegion R K A θ σ = graphOpenInsertedRegion R K A' θ σ := by
  unfold graphOpenInsertedRegion
  refine Finset.sum_congr rfl fun η _ ↦ congrArg (_ * ·) ?_
  exact Finset.prod_congr rfl fun v _ ↦ congrFun (congrFun (hA v.val v.property) _) (σ v)

/-- If a boundary label kills one piece independently of its seam labels, it kills the union. -/
theorem graphOpenInsertedRegion_union_right_zero {P : V → Type*}
    (fill : X) (R S : Finset V) (hd : Disjoint R S)
    (K : Internal (Γ := Γ) (R ∪ S) → Matrix X X ℂ)
    (hK : ∀ e : RegionJoiningEdge (Γ := Γ) R S, K ⟨e.val, e.property.1⟩ = 1)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) (R ∪ S) → X) (σ : (v : Sites (R ∪ S)) → P v.val)
    (e : Boundary (Γ := Γ) S) (he : IsRegionBoundaryEdge (R ∪ S) e.val)
    (hzero : ∀ θ' : Boundary (Γ := Γ) S → X,
      θ' e = θ ⟨e.val, he⟩ →
      graphOpenInsertedRegion S
        (fun f ↦ K ⟨f.val, Finset.mem_union_right _ f.property.1, Finset.mem_union_right _ f.property.2⟩)
        A θ' (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) = 0) :
    graphOpenInsertedRegion (R ∪ S) K A θ σ = 0 := by
  rw [graphOpenInsertedRegion_union_identity_seam fill R S hd K hK A θ σ]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hread : finiteGluingBoundary R S S fill μ θ e = θ ⟨e.val, he⟩ := by
    classical
    have hn : ¬ ((e.val.1.1 ∈ R ∪ S ∧ e.val.1.2 ∈ R ∪ S) ∧
        ¬ (e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) ∧ ¬ (e.val.1.1 ∈ S ∧ e.val.1.2 ∈ S)) := by
      rcases he with hh | hh
      · exact fun h ↦ hh.2 h.1.2
      · exact fun h ↦ hh.1 h.1.1
    unfold finiteGluingBoundary
    rw [dite_eq_right hn, dite_eq_left he]
  rw [hzero _ hread, mul_zero]

end PEPSProofs.GaugeGrouping
