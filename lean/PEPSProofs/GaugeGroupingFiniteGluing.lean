import TNLean.PEPS.GraphOpenRegionGluing
import TNLean.PEPS.TorusLatticeGraph
import Mathlib.Algebra.Group.TypeTags.Basic

/-! Use TNLean's native gluing with the numbered bond labels of the Gaussian PEPS. -/

open TNLean.PEPS ManyBody
open scoped BigOperators

namespace PEPSProofs.GaugeGrouping

variable {V X : Type*} [Fintype V] [LinearOrder V] [Fintype X]
  {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

private abbrev Boundary (R : Finset V) := {e : Edge Γ // IsRegionBoundaryEdge R e}
private abbrev Incident (R : Finset V) := {e : Edge Γ // IsRegionIncidentEdge R e}
private abbrev Sites (R : Finset V) := {v : V // v ∈ R}

/-- Relabeling the virtual alphabet leaves an open coefficient unchanged. -/
theorem graphOpenRegionNetwork_alphabetEquiv {Y : Type*} [Fintype Y]
    {P : V → Type*} (E : X ≃ Y)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (R : Finset V) (θ : Boundary (Γ := Γ) R → X) (σ : (v : Sites R) → P v.val) :
    graphOpenRegionNetwork (fun v x ↦ A v (E.symm ∘ x)) R (E ∘ θ) σ =
      graphOpenRegionNetwork A R θ σ := by
  classical
  unfold graphOpenRegionNetwork
  rw [← ((Equiv.refl (Incident (Γ := Γ) R)).arrowCongr E).sum_comp]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hiff :
      (fun e : Boundary (Γ := Γ) R ↦ E (η ⟨e.val, isRegionBoundaryEdge_touches R e.property⟩)) =
        E ∘ θ ↔
      (fun e : Boundary (Γ := Γ) R ↦ η ⟨e.val, isRegionBoundaryEdge_touches R e.property⟩) = θ := by
    constructor
    · intro h
      funext e
      exact E.injective (congrFun h e)
    · intro h
      exact congrArg (fun z ↦ E ∘ z) h
  rw [show ((Equiv.refl (Incident (Γ := Γ) R)).arrowCongr E) η = E ∘ η from rfl]
  simp only [Function.comp_apply]
  by_cases h : (fun e : Boundary (Γ := Γ) R ↦ η ⟨e.val, isRegionBoundaryEdge_touches R e.property⟩) = θ
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1
    funext e
    exact E.symm_apply_apply _
  · rw [ite_eq_right (fun hh ↦ h (hiff.mp hh)), ite_eq_right h]

omit [Fintype V] [Fintype X] [DecidableRel Γ.Adj] in
/-- Restrict the external or seam label to a boundary edge of one component. -/
noncomputable def finiteGluingBoundary (L S R : Finset V) (fill : X)
    (μ : RegionJoiningEdge (Γ := Γ) L S → X) (θ : Boundary (Γ := Γ) (L ∪ S) → X) :
    Boundary (Γ := Γ) R → X := fun e ↦ by
  classical
  exact if h : (e.val.1.1 ∈ L ∪ S ∧ e.val.1.2 ∈ L ∪ S) ∧
      ¬ (e.val.1.1 ∈ L ∧ e.val.1.2 ∈ L) ∧ ¬ (e.val.1.1 ∈ S ∧ e.val.1.2 ∈ S) then μ ⟨e.val, h⟩
    else if h : IsRegionBoundaryEdge (L ∪ S) e.val then θ ⟨e.val, h⟩ else fill

omit [Fintype V] [Fintype X] [DecidableRel Γ.Adj] in
private theorem regionGluingBoundary_congr {Y : Type*} [Group Y] (E : X ≃ Y)
    (L S R : Finset V) (μ : RegionJoiningEdge (Γ := Γ) L S → X)
    (θ : Boundary (Γ := Γ) (L ∪ S) → X) :
    regionGluingBoundary L S R (E ∘ μ) (E ∘ θ) =
      E ∘ finiteGluingBoundary L S R (E.symm 1) μ θ := by
  funext e
  unfold regionGluingBoundary regionGluingLabels finiteGluingBoundary
  split <;> rename_i h
  · simp only [Function.comp_apply, dite_eq_left h]
  · simp only [Function.comp_apply, dite_eq_right h]
    split <;> rename_i hh
    · rfl
    · rw [E.apply_symm_apply]

/-- TNLean's gluing theorem with the virtual alphabet used for the site tensor entries. -/
theorem graphOpenRegionNetwork_union_fin {P : V → Type*} {d : ℕ} [NeZero d]
    (A : (v : V) → (IncidentEdge Γ v → Fin d) → P v → ℂ)
    (L S : Finset V) (hd : Disjoint L S) (θ : Boundary (Γ := Γ) (L ∪ S) → Fin d)
    (σ : (v : Sites (L ∪ S)) → P v.val) :
    graphOpenRegionNetwork A (L ∪ S) θ σ =
      ∑ μ : RegionJoiningEdge (Γ := Γ) L S → Fin d,
        graphOpenRegionNetwork A L (finiteGluingBoundary L S L 0 μ θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) *
        graphOpenRegionNetwork A S (finiteGluingBoundary L S S 0 μ θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) := by
  classical
  let E := (ZMod.finEquiv d).toEquiv.trans (Multiplicative.ofAdd (α := ZMod d))
  let A' (v : V) (x : IncidentEdge Γ v → Multiplicative (ZMod d)) :=
    A v (E.symm ∘ x)
  have h0 : E.symm 1 = 0 := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact ((ZMod.finEquiv d).map_zero).symm
  rw [← graphOpenRegionNetwork_alphabetEquiv E A]
  change graphOpenRegionNetwork A' (L ∪ S) (E ∘ θ) σ = _
  rw [graphOpenRegionNetwork_union A' L S hd, ← ((Equiv.refl _).arrowCongr E).sum_comp]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [show ((Equiv.refl (RegionJoiningEdge (Γ := Γ) L S)).arrowCongr E) μ = E ∘ μ from rfl]
  rw [regionGluingBoundary_congr E L S L μ θ, regionGluingBoundary_congr E L S S μ θ, h0,
    graphOpenRegionNetwork_alphabetEquiv E A, graphOpenRegionNetwork_alphabetEquiv E A]

/-- Only site tensors in the region enter its open coefficient. -/
theorem graphOpenRegionNetwork_congr_site {P : V → Type*}
    {A A' : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ}
    (R : Finset V) (θ : Boundary (Γ := Γ) R → X) (σ : (v : Sites R) → P v.val)
    (h : ∀ v ∈ R, A v = A' v) :
    graphOpenRegionNetwork A R θ σ = graphOpenRegionNetwork A' R θ σ := by
  unfold graphOpenRegionNetwork
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  split
  · exact Finset.prod_congr rfl fun v _ ↦ by rw [h v.val v.property]
  · rfl

end PEPSProofs.GaugeGrouping
