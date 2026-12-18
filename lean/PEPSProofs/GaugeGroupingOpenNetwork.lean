import TNLean.PEPS.GraphOpenRegionContraction
import TNLean.PEPS.GraphInsertedBondState
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import PEPSProofs.GaugeGroupingExteriorTrace

/-! Open region maps with native inserted matrices on internal bonds. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {V X : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [Fintype X] [DecidableEq X]

private abbrev Vertices (R : Finset V) := {v : V // v ∈ R}
private abbrev Internal (R : Finset V) := {e : Edge Γ // e.1.1 ∈ R ∧ e.1.2 ∈ R}
private abbrev Boundary (R : Finset V) := {e : Edge Γ // IsRegionBoundaryEdge R e}

omit [Fintype V] [DecidableRel Γ.Adj] in
private theorem isBoundary_of_not_internal {R : Finset V} (v : Vertices R)
    (ie : IncidentEdge Γ v.val) (h : ¬ (ie.1.1.1 ∈ R ∧ ie.1.1.2 ∈ R)) :
    IsRegionBoundaryEdge R ie.val := by
  rcases ie.2 with hl | hr
  · have hl' : ie.1.1.1 ∈ R := hl.symm ▸ v.2
    exact Or.inl ⟨hl', fun hr' ↦ h ⟨hl', hr'⟩⟩
  · have hr' : ie.1.1.2 ∈ R := hr.symm ▸ v.2
    exact Or.inr ⟨fun hl' ↦ h ⟨hl', hr'⟩, hr'⟩

/-- The physical tensor at an interior vertex reads its own endpoint of each internal
edge and reads the externally specified label on every boundary edge. -/
def regionalEndpointLabel (R : Finset V) (η : Internal (Γ := Γ) R → X × X)
    (θ : Boundary (Γ := Γ) R → X) (v : Vertices R) (ie : IncidentEdge Γ v.val) : X :=
  if h : ie.1.1.1 ∈ R ∧ ie.1.1.2 ∈ R then
    if ie.1.1.1 = v.val then (η ⟨ie.val, h⟩).2 else (η ⟨ie.val, h⟩).1
  else θ ⟨ie.val, isBoundary_of_not_internal v ie h⟩

/-- Native open-boundary map in the physical output and boundary virtual coordinates. -/
def graphOpenInsertedRegion {P : V → Type*} (R : Finset V)
    (K : Internal (Γ := Γ) R → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) R → X) (σ : (v : Vertices R) → P v.val) : ℂ :=
  ∑ η : Internal (Γ := Γ) R → X × X,
    (∏ e, K e (η e).1 (η e).2) * ∏ v : Vertices R, A v.val (regionalEndpointLabel R η θ v) (σ v)

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem regionalEndpointLabel_diag (R : Finset V) (ξ : Internal (Γ := Γ) R → X)
    (θ : Boundary (Γ := Γ) R → X) (v : Vertices R) (ie : IncidentEdge Γ v.val) :
    regionalEndpointLabel R (fun e ↦ (ξ e, ξ e)) θ v ie =
      (graphRegionIncidentConfigEquiv R).symm (ξ, θ)
        ⟨ie.val, isRegionIncidentEdge_of_regionVertex R v ie⟩ := by
  unfold regionalEndpointLabel
  split
  · rename_i h
    rw [ite_self]
    have hp := congrArg (fun a ↦ a.1 (⟨ie.val,h⟩ : Internal (Γ := Γ) R))
      ((graphRegionIncidentConfigEquiv R).apply_symm_apply (ξ, θ))
    simp only [graphRegionIncidentConfigEquiv_apply_internal] at hp
    exact hp.symm
  · rename_i h
    have hb := isBoundary_of_not_internal v ie h
    have hp := congrArg (fun a ↦ a.2 (⟨ie.val,hb⟩ : Boundary (Γ := Γ) R))
      ((graphRegionIncidentConfigEquiv R).apply_symm_apply (ξ, θ))
    simp only [graphRegionIncidentConfigEquiv_apply_boundary] at hp
    exact hp.symm

/-- With identity insertions, the open-boundary map is exactly TNLean's native map. -/
theorem graphOpenInsertedRegion_one {P : V → Type*} (R : Finset V)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) R → X) (σ : (v : Vertices R) → P v.val) :
    graphOpenInsertedRegion R (fun _ ↦ 1) A θ σ = graphOpenRegionNetwork A R θ σ := by
  classical
  let E := Equiv.arrowProdEquivProdArrow (Internal (Γ := Γ) R) (fun _ ↦ X) (fun _ ↦ X)
  rw [graphOpenInsertedRegion, ← E.symm.sum_comp, Fintype.sum_prod_type,
    graphOpenRegionNetwork_eq_sum_internal]
  simp only [E, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Matrix.one_apply,
    Fintype.prod_boole, ← funext_iff]
  simp
  refine Finset.sum_congr rfl fun ξ _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  congr 1
  funext ie
  exact regionalEndpointLabel_diag R ξ θ v ie

/-- Boundary labels read the endpoint lying inside the given region. -/
def regionalBoundaryFromPairs (R : Finset V) (η : Edge Γ → X × X)
    (e : Boundary (Γ := Γ) R) : X :=
  if e.val.1.1 ∈ R then (η e.val).2 else (η e.val).1

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
theorem regionalEndpointLabel_eq_native (R : Finset V) (η : Edge Γ → X × X)
    (v : Vertices R) (ie : IncidentEdge Γ v.val) :
    regionalEndpointLabel R (fun e ↦ η e.val) (regionalBoundaryFromPairs R η) v ie =
      graphSiteBondEndpointEquiv.symm η v.val ie := by
  unfold regionalEndpointLabel
  split
  · rfl
  · rename_i h
    change (if ie.val.1.1 ∈ R then (η ie.val).2 else (η ie.val).1) =
      (if ie.val.1.1 = v.val then (η ie.val).2 else (η ie.val).1)
    by_cases hv : ie.val.1.1 = v.val
    · simp [hv, v.property]
    · have hvr : ie.val.1.2 = v.val := ie.property.resolve_left hv
      have hnl : ie.val.1.1 ∉ R := fun hl ↦ h ⟨hl, hvr.symm ▸ v.property⟩
      simp [hv, hnl]

omit [DecidableEq X] in
/-- On the full graph every edge is internal, so an inserted open map equals the
native closed contraction for arbitrary bond insertions. -/
theorem graphOpenInsertedRegion_univ {P : V → Type*}
    (K : Edge Γ → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) (Finset.univ : Finset V) → X) (σ : (v : V) → P v) :
    graphOpenInsertedRegion Finset.univ (fun e ↦ K e.val) A θ (fun v ↦ σ v.val) =
      graphInsertedBondNetwork K A σ := by
  classical
  let E : Internal (Γ := Γ) (Finset.univ : Finset V) ≃ Edge Γ :=
    { toFun := Subtype.val
      invFun := fun e ↦ ⟨e, Finset.mem_univ _, Finset.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hθ (η : Edge Γ → X × X) : θ = regionalBoundaryFromPairs Finset.univ η := by
    funext e
    rcases e.property with h | h
    · exact (h.2 (Finset.mem_univ _)).elim
    · exact (h.1 (Finset.mem_univ _)).elim
  unfold graphOpenInsertedRegion graphInsertedBondNetwork
  rw [← (E.arrowCongr (Equiv.refl (X × X))).symm.sum_comp]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hval (e : Internal (Γ := Γ) (Finset.univ : Finset V)) :
      (E.arrowCongr (Equiv.refl (X × X))).symm η e = η e.val := rfl
  simp_rw [hval]
  rw [hθ η]
  apply congrArg₂ (· * ·)
  · exact Fintype.prod_equiv E _ _ fun _ ↦ rfl
  · refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ ↦ Finset.mem_univ _)) _ _
      (fun v ↦ ?_)
    congr 1
    funext ie
    exact regionalEndpointLabel_eq_native Finset.univ η v ie

private abbrev outside (R : Finset V) := SDiff.sdiff Finset.univ R

omit [DecidableRel Γ.Adj] in
private theorem boundary_outside_iff (R : Finset V) (e : Edge Γ) :
    IsRegionBoundaryEdge (outside R) e ↔ IsRegionBoundaryEdge R e := by
  simp only [IsRegionBoundaryEdge, outside, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact or_comm

private def boundaryOutsideEquiv (R : Finset V) : Boundary (Γ := Γ) (outside R) ≃ Boundary (Γ := Γ) R :=
  Equiv.subtypeEquivRight (boundary_outside_iff R)

omit [DecidableRel Γ.Adj] in
private theorem outsideInternal_of_not_boundary (R : Finset V) (e : Edge Γ)
    (hB : ¬ IsRegionBoundaryEdge R e) (hI : ¬ (e.1.1 ∈ R ∧ e.1.2 ∈ R)) :
    e.1.1 ∈ outside R ∧ e.1.2 ∈ outside R := by
  simp only [outside, Finset.mem_sdiff, Finset.mem_univ, true_and]
  unfold IsRegionBoundaryEdge at hB
  tauto

private def splitRegionEdges (R : Finset V) :
    Edge Γ ≃ Boundary (Γ := Γ) R ⊕ (Internal (Γ := Γ) R ⊕ Internal (Γ := Γ) (outside R)) where
  toFun e := if hb : IsRegionBoundaryEdge R e then .inl ⟨e, hb⟩
    else if hi : e.1.1 ∈ R ∧ e.1.2 ∈ R then .inr (.inl ⟨e, hi⟩)
    else .inr (.inr ⟨e, outsideInternal_of_not_boundary R e hb hi⟩)
  invFun
    | .inl e => e.val
    | .inr (.inl e) => e.val
    | .inr (.inr e) => e.val
  left_inv e := by
    dsimp only
    split_ifs <;> rfl
  right_inv e := by
    rcases e with e | e | e
    · simp [e.property]
    · have hn : ¬ IsRegionBoundaryEdge R e.val := by
        rcases e.property with ⟨hl, hr⟩
        simp [IsRegionBoundaryEdge, hl, hr]
      simp [hn, e.property]
    · have hlo : e.val.1.1 ∉ R := (Finset.mem_sdiff.mp e.property.1).2
      have hro : e.val.1.2 ∉ R := (Finset.mem_sdiff.mp e.property.2).2
      simp [IsRegionBoundaryEdge, hlo, hro]

private def splitRegionPairLabels (R : Finset V) :
    (Edge Γ → X × X) ≃
      (Boundary (Γ := Γ) R → X × X) ×
        (Internal (Γ := Γ) R → X × X) × (Internal (Γ := Γ) (outside R) → X × X) :=
  ((splitRegionEdges R).arrowCongr (Equiv.refl (X × X))).trans
    ((Equiv.sumArrowEquivProdArrow ..).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow ..)))

omit [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem splitRegionPairLabels_symm_boundary (R : Finset V)
    (θ : Boundary (Γ := Γ) R → X × X) (ξ : Internal (Γ := Γ) R → X × X)
    (ζ : Internal (Γ := Γ) (outside R) → X × X) (e : Boundary (Γ := Γ) R) :
    (splitRegionPairLabels R).symm (θ, ξ, ζ) e.val = θ e := by
  simp [splitRegionPairLabels, splitRegionEdges, e.property]

omit [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem splitRegionPairLabels_symm_internal (R : Finset V)
    (θ : Boundary (Γ := Γ) R → X × X) (ξ : Internal (Γ := Γ) R → X × X)
    (ζ : Internal (Γ := Γ) (outside R) → X × X) (e : Internal (Γ := Γ) R) :
    (splitRegionPairLabels R).symm (θ, ξ, ζ) e.val = ξ e := by
  have hn : ¬ IsRegionBoundaryEdge R e.val := by
    rcases e.property with ⟨hl, hr⟩
    simp [IsRegionBoundaryEdge, hl, hr]
  simp [splitRegionPairLabels, splitRegionEdges, hn, e.property]

omit [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem splitRegionPairLabels_symm_outside (R : Finset V)
    (θ : Boundary (Γ := Γ) R → X × X) (ξ : Internal (Γ := Γ) R → X × X)
    (ζ : Internal (Γ := Γ) (outside R) → X × X) (e : Internal (Γ := Γ) (outside R)) :
    (splitRegionPairLabels R).symm (θ, ξ, ζ) e.val = ζ e := by
  have hlo : e.val.1.1 ∉ R := (Finset.mem_sdiff.mp e.property.1).2
  have hro : e.val.1.2 ∉ R := (Finset.mem_sdiff.mp e.property.2).2
  simp [splitRegionPairLabels, splitRegionEdges, IsRegionBoundaryEdge, hlo, hro]

private def leftBoundaryPairs (R : Finset V) (θ : Boundary (Γ := Γ) R → X × X) :
    Boundary (Γ := Γ) R → X :=
  fun e ↦ if e.val.1.1 ∈ R then (θ e).2 else (θ e).1

private def rightBoundaryPairs (R : Finset V) (θ : Boundary (Γ := Γ) R → X × X) :
    Boundary (Γ := Γ) (outside R) → X :=
  fun e ↦ if e.val.1.1 ∈ outside R then (θ (boundaryOutsideEquiv R e)).2
    else (θ (boundaryOutsideEquiv R e)).1

omit [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem nativeLabel_split_left (R : Finset V)
    (θ : Boundary (Γ := Γ) R → X × X) (ξ : Internal (Γ := Γ) R → X × X)
    (ζ : Internal (Γ := Γ) (outside R) → X × X) (v : Vertices R) :
    graphSiteBondEndpointEquiv.symm ((splitRegionPairLabels R).symm (θ, ξ, ζ)) v.val =
      regionalEndpointLabel R ξ (leftBoundaryPairs R θ) v := by
  funext ie
  rw [← regionalEndpointLabel_eq_native R _ v ie]
  have h1 : (fun e : Internal (Γ := Γ) R ↦ (splitRegionPairLabels R).symm (θ, ξ, ζ) e.val) = ξ :=
    funext (splitRegionPairLabels_symm_internal R θ ξ ζ)
  have h2 : regionalBoundaryFromPairs R ((splitRegionPairLabels R).symm (θ, ξ, ζ)) =
      leftBoundaryPairs R θ := by
    funext e
    simp [regionalBoundaryFromPairs, leftBoundaryPairs, splitRegionPairLabels_symm_boundary]
  rw [h1, h2]

omit [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem nativeLabel_split_right (R : Finset V)
    (θ : Boundary (Γ := Γ) R → X × X) (ξ : Internal (Γ := Γ) R → X × X)
    (ζ : Internal (Γ := Γ) (outside R) → X × X) (v : Vertices (outside R)) :
    graphSiteBondEndpointEquiv.symm ((splitRegionPairLabels R).symm (θ, ξ, ζ)) v.val =
      regionalEndpointLabel (outside R) ζ (rightBoundaryPairs R θ) v := by
  funext ie
  rw [← regionalEndpointLabel_eq_native (outside R) _ v ie]
  have h1 : (fun e : Internal (Γ := Γ) (outside R) ↦
      (splitRegionPairLabels R).symm (θ, ξ, ζ) e.val) = ζ :=
    funext (splitRegionPairLabels_symm_outside R θ ξ ζ)
  have h2 : regionalBoundaryFromPairs (outside R) ((splitRegionPairLabels R).symm (θ, ξ, ζ)) =
      rightBoundaryPairs R θ := by
    funext e
    have he : (boundaryOutsideEquiv R e).val = e.val := rfl
    have hread := splitRegionPairLabels_symm_boundary R θ ξ ζ (boundaryOutsideEquiv R e)
    rw [he] at hread
    simp only [regionalBoundaryFromPairs, rightBoundaryPairs, hread]
  rw [h1, h2]

omit [DecidableRel Γ.Adj] [Fintype X] [DecidableEq X] in
private theorem nativePhysicalProduct_split {P : V → Type*} (R : Finset V)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) (σ : (v : V) → P v)
    (θ : Boundary (Γ := Γ) R → X × X) (ξ : Internal (Γ := Γ) R → X × X)
    (ζ : Internal (Γ := Γ) (outside R) → X × X) :
    (∏ v, A v (graphSiteBondEndpointEquiv.symm ((splitRegionPairLabels R).symm (θ, ξ, ζ)) v)
      (σ v)) =
    (∏ v : Vertices R, A v.val (regionalEndpointLabel R ξ (leftBoundaryPairs R θ) v) (σ v.val)) *
    (∏ v : Vertices (outside R),
      A v.val (regionalEndpointLabel (outside R) ζ (rightBoundaryPairs R θ) v) (σ v.val)) := by
  let f (v : V) :=
    A v (graphSiteBondEndpointEquiv.symm ((splitRegionPairLabels R).symm (θ, ξ, ζ)) v) (σ v)
  change (∏ v, f v) = _
  rw [← Finset.prod_sdiff (f := f) (Finset.subset_univ R), mul_comm,
    ← Finset.prod_coe_sort R f, ← Finset.prod_coe_sort (outside R) f]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [f, nativeLabel_split_left]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [f, nativeLabel_split_right]

omit [Fintype X] [DecidableEq X] in
private theorem nativeBondProduct_split (R : Finset V) (K : Edge Γ → Matrix X X ℂ)
    (θ : Boundary (Γ := Γ) R → X × X) (ξ : Internal (Γ := Γ) R → X × X)
    (ζ : Internal (Γ := Γ) (outside R) → X × X) :
    (∏ e, K e ((splitRegionPairLabels R).symm (θ, ξ, ζ) e).1
      ((splitRegionPairLabels R).symm (θ, ξ, ζ) e).2) =
    (∏ e : Boundary (Γ := Γ) R, K e.val (θ e).1 (θ e).2) *
      ((∏ e : Internal (Γ := Γ) R, K e.val (ξ e).1 (ξ e).2) *
       (∏ e : Internal (Γ := Γ) (outside R), K e.val (ζ e).1 (ζ e).2)) := by
  let f (e : Edge Γ) := K e ((splitRegionPairLabels R).symm (θ, ξ, ζ) e).1
    ((splitRegionPairLabels R).symm (θ, ξ, ζ) e).2
  change (∏ e, f e) = _
  rw [← (splitRegionEdges R).symm.prod_comp f, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [f, splitRegionEdges, Equiv.coe_fn_symm_mk, splitRegionPairLabels_symm_boundary,
    splitRegionPairLabels_symm_internal, splitRegionPairLabels_symm_outside]

omit [DecidableEq X] in
private theorem graphInsertedBondNetwork_split_pairs {P : V → Type*} (R : Finset V)
    (K : Edge Γ → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (σ : (v : V) → P v) :
    graphInsertedBondNetwork K A σ =
      ∑ θ : Boundary (Γ := Γ) R → X × X,
        (∏ e : Boundary (Γ := Γ) R, K e.val (θ e).1 (θ e).2) *
          (graphOpenInsertedRegion R (fun e ↦ K e.val) A (leftBoundaryPairs R θ)
            (fun v ↦ σ v.val) *
           graphOpenInsertedRegion (outside R) (fun e ↦ K e.val) A (rightBoundaryPairs R θ)
            (fun v ↦ σ v.val)) := by
  classical
  let _ : Fintype (Boundary (Γ := Γ) R → X × X) := inferInstance
  let _ : Fintype (Internal (Γ := Γ) R → X × X) := inferInstance
  let _ : Fintype (Internal (Γ := Γ) (outside R) → X × X) := inferInstance
  rw [graphInsertedBondNetwork, ← (splitRegionPairLabels (Γ := Γ) (X := X) R).symm.sum_comp]
  simp only [Fintype.sum_prod_type, nativeBondProduct_split, nativePhysicalProduct_split,
    graphOpenInsertedRegion]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun ξ _ ↦
    Finset.sum_congr rfl fun ζ _ ↦ ?_
  ring

/-- Closing a native open region uses exactly one common label on each cut edge.
There may be arbitrary insertions inside the region and its exterior. -/
theorem graphInsertedBondNetwork_close_region {P : V → Type*} (R : Finset V)
    (K : Edge Γ → Matrix X X ℂ) (hK : ∀ e : Boundary (Γ := Γ) R, K e.val = 1)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (σ : (v : V) → P v) :
    graphInsertedBondNetwork K A σ =
      ∑ θ : Boundary (Γ := Γ) R → X,
        graphOpenInsertedRegion R (fun e ↦ K e.val) A θ (fun v ↦ σ v.val) *
          graphOpenInsertedRegion (outside R) (fun e ↦ K e.val) A
            (θ ∘ boundaryOutsideEquiv R) (fun v ↦ σ v.val) := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Boundary (Γ := Γ) R) (fun _ ↦ X) (fun _ ↦ X)
  rw [graphInsertedBondNetwork_split_pairs, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [hK, e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Matrix.one_apply,
    Fintype.prod_boole, ← funext_iff]
  simp
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hleft : leftBoundaryPairs R (fun eg ↦ (θ eg, θ eg)) = θ := by
    funext eg
    simp [leftBoundaryPairs]
  have hright : rightBoundaryPairs R (fun eg ↦ (θ eg, θ eg)) = θ ∘ boundaryOutsideEquiv R := by
    funext eg
    simp [rightBoundaryPairs]
  rw [hleft, hright]

/-- Open boundary matrix with all the physical output indices in its rows. -/
def regionalPhysicalMatrix {P : V → Type*} (R : Finset V)
    (K : Edge Γ → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) :
    Matrix ((v : Vertices R) → P v.val) (Boundary (Γ := Γ) R → X) ℂ :=
  Matrix.of fun σ θ ↦ graphOpenInsertedRegion R (fun e ↦ K e.val) A θ σ

/-- Exterior physical outputs as columns, using the same boundary virtual labels as
the inside region. -/
def exteriorPhysicalMatrix {P : V → Type*} (R : Finset V)
    (K : Edge Γ → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) :
    Matrix (Boundary (Γ := Γ) R → X) ((v : Vertices (outside R)) → P v.val) ℂ :=
  Matrix.of fun θ σ ↦ graphOpenInsertedRegion (outside R) (fun e ↦ K e.val) A
    (θ ∘ boundaryOutsideEquiv R) σ

private def physicalRegionSplit (R : Finset V) (P : V → Type*) :
    ((v : V) → P v) ≃ ((v : Vertices R) → P v.val) × ((v : Vertices (outside R)) → P v.val) where
  toFun σ := (fun v ↦ σ v.val, fun v ↦ σ v.val)
  invFun σ v := if h : v ∈ R then σ.1 ⟨v,h⟩
    else σ.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  left_inv σ := by funext v; dsimp only; split <;> rfl
  right_inv σ := by
    apply Prod.ext
    · funext v
      simp [v.property]
    · funext v
      simp [(Finset.mem_sdiff.mp v.property).2]

open scoped Matrix.Norms.Frobenius in
/-- With identity joining edges, the norm of the actual inserted graph state is the
positive exterior functional applied to the region's boundary Gram matrix. -/
theorem graphInsertedBondNetwork_normSq_eq_exteriorGramTrace {P : V → Type*} [∀ v, Fintype (P v)]
    (R : Finset V) (K : Edge Γ → Matrix X X ℂ) (hK : ∀ e : Boundary (Γ := Γ) R, K e.val = 1)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ) :
    (∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork K A σ‖ ^ 2) =
      (exteriorGramTrace (exteriorPhysicalMatrix R K A)
        ((regionalPhysicalMatrix R K A)ᴴ * regionalPhysicalMatrix R K A)).re := by
  classical
  let E := physicalRegionSplit R P
  let T := regionalPhysicalMatrix R K A * exteriorPhysicalMatrix R K A
  have hterm (σ : (v : V) → P v) :
      graphInsertedBondNetwork K A σ = T (E σ).1 (E σ).2 := by
    rw [graphInsertedBondNetwork_close_region R K hK]
    change _ = (regionalPhysicalMatrix R K A * exteriorPhysicalMatrix R K A) (E σ).1 (E σ).2
    rw [Matrix.mul_apply]
    rfl
  rw [exteriorGramTrace_gram_re, ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq]
  simp_rw [hterm]
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Equiv.apply_symm_apply]
  exact Finset.sum_comm

open scoped MatrixOrder ComplexOrder in
/-- Adding a physical record on one region obeys its local Gram comparison in the full
graph state, with any insertions and physical registers already in the exterior. -/
theorem graphInsertedBondNetwork_normSq_le_sum_of_region_gram {P : V → Type*}
    [∀ v, Fintype (P v)] {J : Type*} [Fintype J]
    (R : Finset V) (K : Edge Γ → Matrix X X ℂ) (record : J → Edge Γ → Matrix X X ℂ)
    (hK : ∀ e : Boundary (Γ := Γ) R, K e.val = 1)
    (hrecord : ∀ j (e : Boundary (Γ := Γ) R), record j e.val = 1)
    (hext : ∀ j (e : Internal (Γ := Γ) (outside R)), record j e.val = K e.val)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (hgram : (2 : ℂ) • ((regionalPhysicalMatrix R K A)ᴴ * regionalPhysicalMatrix R K A) ≤
      ∑ j, (regionalPhysicalMatrix R (record j) A)ᴴ * regionalPhysicalMatrix R (record j) A) :
    2 * (∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork K A σ‖ ^ 2) ≤
      ∑ j, ∑ σ : (v : V) → P v, ‖graphInsertedBondNetwork (record j) A σ‖ ^ 2 := by
  classical
  let Φ := exteriorGramTrace (exteriorPhysicalMatrix R K A)
  let B (j : J) := regionalPhysicalMatrix R (record j) A
  have hExtEq (j : J) : exteriorPhysicalMatrix R (record j) A = exteriorPhysicalMatrix R K A := by
    ext θ σ
    simp only [exteriorPhysicalMatrix, Matrix.of_apply, hext]
  have horder := (Complex.le_def.mp (OrderHomClass.monotone Φ hgram)).1
  rw [map_smul, smul_eq_mul] at horder
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at horder
  simp_rw [graphInsertedBondNetwork_normSq_eq_exteriorGramTrace R K hK A,
    fun j ↦ graphInsertedBondNetwork_normSq_eq_exteriorGramTrace R (record j) (hrecord j) A,
    hExtEq]
  refine horder.trans_eq ?_
  change (Φ (∑ j, (B j)ᴴ * B j)).re = ∑ j, (Φ ((B j)ᴴ * B j)).re
  rw [map_sum]
  exact map_sum Complex.reAddGroupHom (fun j ↦ Φ ((B j)ᴴ * B j)) Finset.univ

end PEPSProofs.GaugeGrouping
