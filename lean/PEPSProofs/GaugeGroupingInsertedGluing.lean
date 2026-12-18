import PEPSProofs.GaugeGroupingOpenNetwork
import PEPSProofs.GaugeGroupingFiniteGluing

/-! Represent native bond insertions by site factors on paired virtual labels. -/

open TNLean.PEPS ManyBody
open scoped BigOperators Matrix

namespace PEPSProofs.GaugeGrouping

variable {V X : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  [Fintype X]

private abbrev Sites (R : Finset V) := {v : V // v ∈ R}
private abbrev Internal (R : Finset V) := {e : Edge Γ // e.1.1 ∈ R ∧ e.1.2 ∈ R}
private abbrev Boundary (R : Finset V) := {e : Edge Γ // IsRegionBoundaryEdge R e}
private abbrev Outgoing (R : Finset V) (v : Sites R) :=
  {e : Internal (Γ := Γ) R // e.val.1.1 = v.val}

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private def internalTailEquiv (R : Finset V) :
    (Σ v : Sites R, Outgoing (Γ := Γ) R v) ≃ Internal (Γ := Γ) R where
  toFun q := q.2.val
  invFun e := ⟨⟨e.val.1.1, e.property.1⟩, ⟨e, rfl⟩⟩
  left_inv q := by
    rcases q with ⟨⟨v, hv⟩, ⟨e, he⟩⟩
    dsimp at he
    subst v
    rfl
  right_inv _ := rfl

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private def outgoingIncident (R : Finset V) (v : Sites R) (e : Outgoing (Γ := Γ) R v) :
    IncidentEdge Γ v.val :=
  ⟨e.val.val, Or.inl e.property⟩

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private def localEndpointOfPair (v : V) (x : IncidentEdge Γ v → X × X) :
    IncidentEdge Γ v → X :=
  fun e ↦ if e.val.1.1 = v then (x e).2 else (x e).1

open Classical in
/-- One ordinary tensor on paired virtual labels, putting each inserted matrix on
exactly the tail vertex of its internal bond. -/
noncomputable def insertedRegionPairTensor {P : V → Type*} (R : Finset V)
    (K : Internal (Γ := Γ) R → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (v : V) (x : IncidentEdge Γ v → X × X) (σ : P v) : ℂ :=
  if hv : v ∈ R then
    (∏ e : Outgoing (Γ := Γ) R ⟨v, hv⟩,
      K e.val (x (outgoingIncident R ⟨v, hv⟩ e)).1 (x (outgoingIncident R ⟨v, hv⟩ e)).2) *
        A v (localEndpointOfPair v x) σ
  else 0

private def pairIncidentLabels (R : Finset V)
    (η : Internal (Γ := Γ) R → X × X) (θ : Boundary (Γ := Γ) R → X × X)
    (v : Sites R) : IncidentEdge Γ v.val → X × X :=
  fun e ↦ (graphRegionIncidentConfigEquiv R).symm (η, θ)
    ⟨e.val, isRegionIncidentEdge_of_regionVertex R v e⟩

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private theorem pairIncidentLabels_internal (R : Finset V) (η : Internal (Γ := Γ) R → X × X)
    (θ : Boundary (Γ := Γ) R → X × X) (v : Sites R)
    (e : IncidentEdge Γ v.val) (he : e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) :
    pairIncidentLabels R η θ v e = η ⟨e.val, he⟩ := by
  have h := congrArg (fun f ↦ f.1 (⟨e.val, he⟩ : Internal (Γ := Γ) R))
    ((graphRegionIncidentConfigEquiv R).apply_symm_apply (η, θ))
  simpa only [graphRegionIncidentConfigEquiv_apply_internal, pairIncidentLabels] using h

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private theorem pairIncidentLabels_boundary (R : Finset V) (η : Internal (Γ := Γ) R → X × X)
    (θ : Boundary (Γ := Γ) R → X × X) (v : Sites R)
    (e : IncidentEdge Γ v.val) (he : IsRegionBoundaryEdge R e.val) :
    pairIncidentLabels R η θ v e = θ ⟨e.val, he⟩ := by
  have h := congrArg (fun f ↦ f.2 (⟨e.val, he⟩ : Boundary (Γ := Γ) R))
    ((graphRegionIncidentConfigEquiv R).apply_symm_apply (η, θ))
  simpa only [graphRegionIncidentConfigEquiv_apply_boundary, pairIncidentLabels] using h

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private theorem pairIncidentLabels_localEndpoint (R : Finset V)
    (η : Internal (Γ := Γ) R → X × X) (θ : Boundary (Γ := Γ) R → X) (v : Sites R) :
    localEndpointOfPair v.val (pairIncidentLabels R η (fun e ↦ (θ e, θ e)) v) =
      regionalEndpointLabel R η θ v := by
  funext e
  unfold regionalEndpointLabel localEndpointOfPair
  by_cases hi : e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R
  · rw [dite_eq_left hi, pairIncidentLabels_internal R _ _ v e hi]
  · have hb : IsRegionBoundaryEdge R e.val := by
      rcases e.property with ht | hh
      · exact Or.inl ⟨ht.symm ▸ v.property, fun h ↦ hi ⟨ht.symm ▸ v.property, h⟩⟩
      · exact Or.inr ⟨fun h ↦ hi ⟨h, hh.symm ▸ v.property⟩, hh.symm ▸ v.property⟩
    rw [dite_eq_right hi, pairIncidentLabels_boundary R _ _ v e hb, ite_self]

/-- The inserted contraction is an ordinary TNLean contraction after doubling its
label alphabet and placing each local matrix factor on one endpoint. -/
theorem graphOpenInsertedRegion_eq_pairTensor {P : V → Type*} (R : Finset V)
    (K : Internal (Γ := Γ) R → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) R → X) (σ : (v : Sites R) → P v.val) :
    graphOpenInsertedRegion R K A θ σ =
      graphOpenRegionNetwork (insertedRegionPairTensor R K A) R (fun e ↦ (θ e, θ e)) σ := by
  classical
  rw [graphOpenInsertedRegion, graphOpenRegionNetwork_eq_sum_internal]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hsite (v : Sites R) :
      insertedRegionPairTensor R K A v.val (pairIncidentLabels R η (fun e ↦ (θ e, θ e)) v) (σ v) =
        (∏ e : Outgoing (Γ := Γ) R v, K e.val (η e.val).1 (η e.val).2) *
          A v.val (regionalEndpointLabel R η θ v) (σ v) := by
    unfold insertedRegionPairTensor
    rw [dite_eq_left v.property, pairIncidentLabels_localEndpoint]
    congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [pairIncidentLabels_internal R _ _ v _ e.val.property]
    rfl
  change _ = ∏ v : Sites R,
    insertedRegionPairTensor R K A v.val (pairIncidentLabels R η (fun e ↦ (θ e, θ e)) v) (σ v)
  simp only [hsite, Finset.prod_mul_distrib]
  congr 1
  let f (e : Internal (Γ := Γ) R) := K e (η e).1 (η e).2
  change (∏ e, f e) = ∏ v : Sites R, ∏ e : Outgoing (Γ := Γ) R v, f e.val
  calc
    _ = ∏ q : (Σ v : Sites R, Outgoing (Γ := Γ) R v), f q.2.val :=
      (Fintype.prod_equiv (internalTailEquiv R) _ _ (fun _ ↦ rfl)).symm
    _ = _ := Fintype.prod_sigma' (fun (v : Sites R) (e : Outgoing (Γ := Γ) R v) ↦ f e.val)


omit [Fintype X] in
/-- Restricting a pair tensor to a smaller region preserves its local factors
when its exposed labels are diagonal and the matrices on the exposed internal edges are identities. -/
private theorem insertedRegionPairTensor_restrict [DecidableEq X] {P : V → Type*}
    {R U : Finset V} (hRU : R ⊆ U) (K : Internal (Γ := Γ) U → Matrix X X ℂ)
    (hK : ∀ e : Internal (Γ := Γ) U, IsRegionBoundaryEdge R e.val → K e = 1)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (v : Sites R) (x : IncidentEdge Γ v.val → X × X) (σ : P v.val)
    (hx : ∀ e, IsRegionBoundaryEdge R e.val → (x e).1 = (x e).2) :
    insertedRegionPairTensor U K A v.val x σ =
      insertedRegionPairTensor R (fun e ↦ K ⟨e.val, hRU e.property.1, hRU e.property.2⟩) A
        v.val x σ := by
  classical
  let u : Sites U := ⟨v.val, hRU v.property⟩
  let E : Outgoing (Γ := Γ) R v ↪ Outgoing (Γ := Γ) U u :=
    ⟨fun e ↦ ⟨⟨e.val.val, hRU e.val.property.1, hRU e.val.property.2⟩, e.property⟩,
      fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun q : Outgoing (Γ := Γ) U u ↦ q.val.val) he))⟩
  unfold insertedRegionPairTensor
  rw [dite_eq_left u.property, dite_eq_left v.property]
  congr 1
  let f (e : Outgoing (Γ := Γ) U u) :=
    K e.val (x (outgoingIncident U u e)).1 (x (outgoingIncident U u e)).2
  change (∏ e, f e) = ∏ e, f (E e)
  rw [← Finset.prod_map]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  have ht : e.val.val.1.1 ∈ R := e.property.symm ▸ v.property
  have hh : e.val.val.1.2 ∉ R := by
    intro hh
    apply he
    exact Finset.mem_map.mpr ⟨⟨⟨e.val.val, ht, hh⟩, e.property⟩, Finset.mem_univ _, rfl⟩
  have hb : IsRegionBoundaryEdge R e.val.val := Or.inl ⟨ht, hh⟩
  simp only [f, hK e.val hb, Matrix.one_apply]
  exact ite_eq_left (hx _ hb)

private theorem pairTensor_openRegion_restrict [DecidableEq X] {P : V → Type*}
    {R U : Finset V} (hRU : R ⊆ U) (K : Internal (Γ := Γ) U → Matrix X X ℂ)
    (hK : ∀ e : Internal (Γ := Γ) U, IsRegionBoundaryEdge R e.val → K e = 1)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) R → X) (σ : (v : Sites R) → P v.val) :
    graphOpenRegionNetwork (insertedRegionPairTensor U K A) R (fun e ↦ (θ e, θ e)) σ =
      graphOpenInsertedRegion R (fun e ↦ K ⟨e.val, hRU e.property.1, hRU e.property.2⟩) A θ σ := by
  classical
  rw [graphOpenInsertedRegion_eq_pairTensor, graphOpenRegionNetwork_eq_sum_internal,
    graphOpenRegionNetwork_eq_sum_internal]
  refine Finset.sum_congr rfl fun η _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  refine insertedRegionPairTensor_restrict hRU K hK A v
    (pairIncidentLabels R η (fun e ↦ (θ e, θ e)) v) (σ v) ?_
  intro e he
  rw [pairIncidentLabels_boundary R _ _ v e he]

private theorem pairTensor_openRegion_eq_zero_of_offDiagonal [DecidableEq X] {P : V → Type*}
    {R U : Finset V} (K : Internal (Γ := Γ) U → Matrix X X ℂ)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) R → X × X) (σ : (v : Sites R) → P v.val)
    (e : Internal (Γ := Γ) U) (ht : e.val.1.1 ∈ R)
    (h : IsRegionBoundaryEdge R e.val) (he : K e = 1)
    (hne : (θ ⟨e.val, h⟩).1 ≠ (θ ⟨e.val, h⟩).2) :
    graphOpenRegionNetwork (insertedRegionPairTensor U K A) R θ σ = 0 := by
  classical
  rw [graphOpenRegionNetwork_eq_sum_internal]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  let v₀ : Sites R := ⟨e.val.1.1, ht⟩
  let u₀ : Sites U := ⟨e.val.1.1, e.property.1⟩
  let e₀ : Outgoing (Γ := Γ) U u₀ := ⟨e, rfl⟩
  apply Finset.prod_eq_zero (Finset.mem_univ v₀)
  unfold insertedRegionPairTensor
  rw [dite_eq_left u₀.property]
  have hprod :
      (∏ g : Outgoing (Γ := Γ) U u₀, K g.val
        (pairIncidentLabels R η θ v₀ (outgoingIncident U u₀ g)).1
        (pairIncidentLabels R η θ v₀ (outgoingIncident U u₀ g)).2) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ e₀)
    rw [show e₀.val = e from rfl, he,
      pairIncidentLabels_boundary R _ _ v₀ _ h, Matrix.one_apply]
    exact ite_eq_right hne
  change (∏ g : Outgoing (Γ := Γ) U u₀, K g.val
      (pairIncidentLabels R η θ v₀ (outgoingIncident U u₀ g)).1
      (pairIncidentLabels R η θ v₀ (outgoingIncident U u₀ g)).2) * _ = 0
  rw [hprod, zero_mul]


omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private theorem finiteGluingBoundary_map {Y : Type*} (f : X → Y)
    (R S T : Finset V) (fill : X) (η : RegionJoiningEdge (Γ := Γ) R S → X)
    (θ : Boundary (Γ := Γ) (R ∪ S) → X) :
    finiteGluingBoundary R S T (f fill) (f ∘ η) (f ∘ θ) =
      f ∘ finiteGluingBoundary R S T fill η θ := by
  funext e
  unfold finiteGluingBoundary
  simp only [Function.comp_apply]
  split
  · rfl
  · split <;> rfl

private theorem graphOpenRegionNetwork_union_finite {P : V → Type*} (fill : X)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (R S : Finset V) (hd : Disjoint R S) (θ : Boundary (Γ := Γ) (R ∪ S) → X)
    (σ : (v : Sites (R ∪ S)) → P v.val) :
    graphOpenRegionNetwork A (R ∪ S) θ σ =
      ∑ μ : RegionJoiningEdge (Γ := Γ) R S → X,
        graphOpenRegionNetwork A R (finiteGluingBoundary R S R fill μ θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) *
        graphOpenRegionNetwork A S (finiteGluingBoundary R S S fill μ θ)
          (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) := by
  classical
  let : Nonempty X := ⟨fill⟩
  let : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  let F := Fintype.equivFin X
  let E := F.trans (Equiv.swap (F fill) 0)
  let A' (v : V) (x : IncidentEdge Γ v → Fin (Fintype.card X)) := A v (E.symm ∘ x)
  have h0 : E fill = 0 := Equiv.swap_apply_left _ _
  rw [← graphOpenRegionNetwork_alphabetEquiv E A]
  change graphOpenRegionNetwork A' (R ∪ S) (E ∘ θ) σ = _
  rw [graphOpenRegionNetwork_union_fin A' R S hd, ← ((Equiv.refl _).arrowCongr E).sum_comp]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [show ((Equiv.refl (RegionJoiningEdge (Γ := Γ) R S)).arrowCongr E) μ = E ∘ μ from rfl,
    ← h0, finiteGluingBoundary_map E R S R fill μ θ, finiteGluingBoundary_map E R S S fill μ θ,
    graphOpenRegionNetwork_alphabetEquiv E A, graphOpenRegionNetwork_alphabetEquiv E A]

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private theorem joining_of_boundary_left {R S : Finset V} (hd : Disjoint R S)
    (e : Internal (Γ := Γ) (R ∪ S)) (he : IsRegionBoundaryEdge R e.val) :
    ¬ (e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) ∧ ¬ (e.val.1.1 ∈ S ∧ e.val.1.2 ∈ S) := by
  have hh := Finset.disjoint_left.mp hd
  rcases he with h | h
  · exact ⟨fun h' ↦ h.2 h'.2, fun h' ↦ hh h.1 h'.1⟩
  · exact ⟨fun h' ↦ h.1 h'.1, fun h' ↦ hh h.2 h'.2⟩

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype X] in
private theorem joining_of_boundary_right {R S : Finset V} (hd : Disjoint R S)
    (e : Internal (Γ := Γ) (R ∪ S)) (he : IsRegionBoundaryEdge S e.val) :
    ¬ (e.val.1.1 ∈ R ∧ e.val.1.2 ∈ R) ∧ ¬ (e.val.1.1 ∈ S ∧ e.val.1.2 ∈ S) := by
  have hh := Finset.disjoint_left.mp hd
  rcases he with h | h
  · exact ⟨fun h' ↦ hh h'.1 h.1, fun h' ↦ h.2 h'.2⟩
  · exact ⟨fun h' ↦ hh h'.2 h.2, fun h' ↦ h.1 h'.1⟩

/-- Actual inserted rectangles glue with a single common label on each unrecorded seam bond.
The matrices on edges internal to either part stay in its own contraction. -/
theorem graphOpenInsertedRegion_union_identity_seam [DecidableEq X]
    {P : V → Type*} (fill : X) (R S : Finset V) (hd : Disjoint R S)
    (K : Internal (Γ := Γ) (R ∪ S) → Matrix X X ℂ)
    (hK : ∀ e : RegionJoiningEdge (Γ := Γ) R S, K ⟨e.val, e.property.1⟩ = 1)
    (A : (v : V) → (IncidentEdge Γ v → X) → P v → ℂ)
    (θ : Boundary (Γ := Γ) (R ∪ S) → X) (σ : (v : Sites (R ∪ S)) → P v.val) :
    graphOpenInsertedRegion (R ∪ S) K A θ σ =
      ∑ μ : RegionJoiningEdge (Γ := Γ) R S → X,
        graphOpenInsertedRegion R
          (fun e ↦ K ⟨e.val, Finset.mem_union_left _ e.property.1, Finset.mem_union_left _ e.property.2⟩)
          A (finiteGluingBoundary R S R fill μ θ) (fun v ↦ σ ⟨v.val, Finset.mem_union_left _ v.property⟩) *
        graphOpenInsertedRegion S
          (fun e ↦ K ⟨e.val, Finset.mem_union_right _ e.property.1, Finset.mem_union_right _ e.property.2⟩)
          A (finiteGluingBoundary R S S fill μ θ) (fun v ↦ σ ⟨v.val, Finset.mem_union_right _ v.property⟩) := by
  classical
  let J := RegionJoiningEdge (Γ := Γ) R S
  let diag (x : X) := (x, x)
  let E : (J → X) ↪ (J → X × X) := ⟨fun q ↦ diag ∘ q, fun _ _ h ↦
    funext fun j ↦ congrArg Prod.fst (congrFun h j)⟩
  let B := insertedRegionPairTensor (R ∪ S) K A
  let θR (μ : J → X × X) := finiteGluingBoundary R S R (diag fill) μ (diag ∘ θ)
  let θS (μ : J → X × X) := finiteGluingBoundary R S S (diag fill) μ (diag ∘ θ)
  let σR (v : Sites R) := σ ⟨v.val, Finset.mem_union_left _ v.property⟩
  let σS (v : Sites S) := σ ⟨v.val, Finset.mem_union_right _ v.property⟩
  let f (μ : J → X × X) := graphOpenRegionNetwork B R (θR μ) σR *
    graphOpenRegionNetwork B S (θS μ) σS
  rw [graphOpenInsertedRegion_eq_pairTensor]
  change graphOpenRegionNetwork B (R ∪ S) (diag ∘ θ) σ = _
  rw [graphOpenRegionNetwork_union_finite (diag fill) B R S hd]
  change (∑ μ : J → X × X, f μ) = _
  calc
    _ = ∑ q : J → X, f (E q) := by
      rw [← Finset.sum_map]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun μ _ hm ↦ ?_
      have hneq : ∃ j, (μ j).1 ≠ (μ j).2 := by
        by_contra hh
        push Not at hh
        apply hm
        refine Finset.mem_map.mpr ⟨fun j ↦ (μ j).1, Finset.mem_univ _, ?_⟩
        funext j
        exact Prod.ext rfl (hh j)
      obtain ⟨j, hj⟩ := hneq
      have hb := regionJoiningEdge_boundary R S hd j
      rcases Finset.mem_union.mp j.property.1.1 with hr | hs
      · have hbR : (θR μ ⟨j.val, hb.1⟩).1 ≠ (θR μ ⟨j.val, hb.1⟩).2 := by
          unfold θR finiteGluingBoundary
          simpa only [dite_eq_left j.property] using hj
        unfold f
        rw [pairTensor_openRegion_eq_zero_of_offDiagonal K A (θR μ) σR
          ⟨j.val, j.property.1⟩ hr hb.1 (hK j) hbR, zero_mul]
      · have hbS : (θS μ ⟨j.val, hb.2⟩).1 ≠ (θS μ ⟨j.val, hb.2⟩).2 := by
          unfold θS finiteGluingBoundary
          simpa only [dite_eq_left j.property] using hj
        unfold f
        rw [pairTensor_openRegion_eq_zero_of_offDiagonal K A (θS μ) σS
          ⟨j.val, j.property.1⟩ hs hb.2 (hK j) hbS, mul_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      unfold f θR θS
      change graphOpenRegionNetwork B R
        (finiteGluingBoundary R S R (diag fill) (diag ∘ μ) (diag ∘ θ)) σR *
        graphOpenRegionNetwork B S
          (finiteGluingBoundary R S S (diag fill) (diag ∘ μ) (diag ∘ θ)) σS = _
      rw [finiteGluingBoundary_map, finiteGluingBoundary_map]
      change graphOpenRegionNetwork B R (fun e ↦
            ((finiteGluingBoundary R S R fill μ θ) e, (finiteGluingBoundary R S R fill μ θ) e)) σR *
          graphOpenRegionNetwork B S (fun e ↦
            ((finiteGluingBoundary R S S fill μ θ) e, (finiteGluingBoundary R S S fill μ θ) e)) σS = _
      rw [pairTensor_openRegion_restrict (U := R ∪ S) (fun _ h ↦ Finset.mem_union_left _ h) K
          (fun e h ↦ hK ⟨e.val, e.property, joining_of_boundary_left hd e h⟩) A,
        pairTensor_openRegion_restrict (U := R ∪ S) (fun _ h ↦ Finset.mem_union_right _ h) K
          (fun e h ↦ hK ⟨e.val, e.property, joining_of_boundary_right hd e h⟩) A]

end PEPSProofs.GaugeGrouping
