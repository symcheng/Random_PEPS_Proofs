import PEPSProofs.ReadoutDeletionEightPlanEarlierEdges

/-! Select all earlier exterior legs of an ordinary adjacent pair
using the original native cut. -/

open TNLean.PEPS (IncidentEdge incidentEdgeEquivNeighborFinset)
open scoped BigOperators

noncomputable section

namespace PEPSProofs.ReadoutBorn

open FrontierFive.Cut

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ReadoutGraphDimer

attribute [local instance] endpointClosedFintype

/-- Boundary edges with an endpoint in the already removed set. -/
def earlierBoundary (P : ReadoutGraphDimer G) (R : Finset V) : Finset P.outside.BoundaryEdge :=
  Finset.univ.filter fun e ↦ e.val.val.1 ∈ R ∨ e.val.val.2 ∈ R

omit [DecidableRel G.Adj] in
theorem vertex_mem_sites (P : ReadoutGraphDimer G) (i : Fin 2) : (P.vertex i).val ∈ P.sites := by
  fin_cases i
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem earlierBoundary_closed (P : ReadoutGraphDimer G) (R : Finset V) (hR : Disjoint R P.sites)
    (e : P.outside.BoundaryEdge) (he : e ∈ P.earlierBoundary R)
    (v : P.outside.Remaining)
    (hv : e.val.val.1 = v.val ∨ e.val.val.2 = v.val) : v.val ∈ R := by
  have hEarlier := (Finset.mem_filter.mp he).2
  have hBd : (e.val.val.1 ∈ P.sites ∧ e.val.val.2 ∉ P.sites) ∨
      (e.val.val.1 ∉ P.sites ∧ e.val.val.2 ∈ P.sites) := e.property
  have hOut : v.val ∉ P.sites := v.property
  have hDisj := Finset.disjoint_left.mp hR
  rcases hv with hv | hv
  · rw [← hv] at hOut ⊢
    by_contra he'
    have h₂ := hEarlier.resolve_left he'
    exact hDisj h₂ ((hBd.resolve_left fun h ↦ hOut h.1).2)
  · rw [← hv] at hOut ⊢
    by_contra he'
    have h₁ := hEarlier.resolve_right he'
    exact hDisj h₁ ((hBd.resolve_right fun h ↦ hOut h.2).1)

set_option maxHeartbeats 750000 in
private def earlierBoundaryEquiv (P : ReadoutGraphDimer G) (R : Finset V)
    (hR : Disjoint R P.sites) (i : Fin 2) :
    P.RestrictedEndpointBoundary i (fun e ↦ e ∈ P.earlierBoundary R) ≃
      {w // w ∈ G.neighborFinset (P.vertex i).val ∩ R} := by
  let v := (P.vertex i).val
  have hv := P.vertex_mem_sites i
  have hvR : v ∉ R := fun h ↦ Finset.disjoint_left.mp hR h hv
  let e := incidentEdgeEquivNeighborFinset G v
  let f (w : P.RestrictedEndpointBoundary i (fun e ↦ e ∈ P.earlierBoundary R)) : IncidentEdge G v :=
    ⟨w.val.val.val, w.val.property⟩
  let t (w : P.RestrictedEndpointBoundary i (fun e ↦ e ∈ P.earlierBoundary R)) :
      {u // u ∈ G.neighborFinset v ∩ R} :=
    ⟨(e (f w)).val, Finset.mem_inter.mpr ⟨(e (f w)).property, by
      have h := (Finset.mem_filter.mp w.property).2
      change (IncidentEdge.other G (f w)) ∈ R
      unfold IncidentEdge.other
      dsimp only [f]
      split_ifs with hx
      · exact h.resolve_left (fun h₁ ↦ hvR (hx ▸ h₁))
      · exact h.resolve_right (fun h₂ ↦ hvR
          (show (P.vertex i).val ∈ R from (w.val.property.resolve_left hx) ▸ h₂))⟩⟩
  refine Equiv.ofBijective t ⟨?_, ?_⟩
  · intro x y h
    have hy : e (f x) = e (f y) :=
      Subtype.ext (congrArg (fun u : {u // u ∈ G.neighborFinset v ∩ R} ↦ u.val) h)
    have hh : f x = f y := e.injective hy
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : IncidentEdge G v ↦ x.val) hh)))
  · intro w
    have hW := Finset.mem_inter.mp w.property
    let u : G.neighborFinset v := ⟨w.val, hW.1⟩
    let z := e.symm u
    have hw : w.val ∉ P.sites := Finset.disjoint_left.mp hR hW.2
    have hAdj := (G.mem_neighborFinset v w.val).mp hW.1
    have hz : z.val = ManyBody.Edge.ofAdj hAdj := rfl
    have hEnd := ManyBody.Edge.ofAdj_endpoints hAdj
    have hBd : P.outside.IsBoundary z.val := by
      rw [hz]
      change ((ManyBody.Edge.ofAdj hAdj).val.1 ∈ P.sites ∧
        (ManyBody.Edge.ofAdj hAdj).val.2 ∉ P.sites) ∨
        ((ManyBody.Edge.ofAdj hAdj).val.1 ∉ P.sites ∧ (ManyBody.Edge.ofAdj hAdj).val.2 ∈ P.sites)
      rcases hEnd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁.symm ▸ hv, h₂.symm ▸ hw⟩
      · exact Or.inr ⟨h₁.symm ▸ hw, h₂.symm ▸ hv⟩
    let a : P.outside.BoundaryEdge := ⟨z.val, hBd⟩
    have hEa : a ∈ P.earlierBoundary R := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change z.val.val.1 ∈ R ∨ z.val.val.2 ∈ R
      rw [hz]
      exact hEnd.elim (fun h ↦ Or.inr (h.2.symm ▸ hW.2)) (fun h ↦ Or.inl (h.1.symm ▸ hW.2))
    let b : P.RestrictedEndpointBoundary i (fun e ↦ e ∈ P.earlierBoundary R) :=
      ⟨⟨a, z.property⟩, hEa⟩
    refine ⟨b, Subtype.ext ?_⟩
    change (e (e.symm u)).val = w.val
    rw [e.apply_symm_apply]

theorem earlierBoundary_card_at (P : ReadoutGraphDimer G) (R : Finset V)
    (hR : Disjoint R P.sites) (i : Fin 2) :
    Fintype.card (P.RestrictedEndpointBoundary i (fun e ↦ e ∈ P.earlierBoundary R)) =
      readoutEightEarlierDegree G R (P.vertex i).val :=
  (Fintype.card_congr (P.earlierBoundaryEquiv R hR i)).trans (Fintype.card_coe _)

end ReadoutGraphDimer

/-- At a pair with both endpoints new, each endpoint has at most three
earlier neighbors, since it already uses a leg on its partner. -/
theorem readoutEightEarlierDegree_le_three {v w : V} {R : Finset V}
    (hAdj : G.Adj v w) (hW : w ∉ R) (hDegree : G.degree v ≤ 4) :
    readoutEightEarlierDegree G R v ≤ 3 := by
  have hlt : readoutEightEarlierDegree G R v < (G.neighborFinset v).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h ↦ hW
      ((Finset.mem_inter.mp (h.symm ▸ (G.mem_neighborFinset v w).mpr hAdj)).2)⟩
  rw [G.card_neighborFinset_eq_degree] at hlt
  omega

/-- Build an ordinary dimer block from its earlier neighbors and cover
all induced edges at this step. -/
theorem readoutEight_ordinary_dimer_block (R : Finset V) (P : ReadoutGraphDimer G)
    (hR : Disjoint R P.sites) (hDegree : ∀ v, G.degree v ≤ 4)
    (hL : 1 ≤ readoutEightEarlierDegree G R P.left)
    (hOrder : readoutEightEarlierDegree G R P.left ≤ readoutEightEarlierDegree G R P.right) :
    ∃ block : ReadoutEightCoreBlock G R P.sites,
      block.allPredecessors ∧ block.tally = ⟨0, 0, 2,
        readoutEightEarlierDegree G R P.left + readoutEightEarlierDegree G R P.right + 1⟩ := by
  let i := readoutEightEarlierDegree G R P.left
  let j := readoutEightEarlierDegree G R P.right
  have hLmem : P.left ∈ P.sites := Finset.mem_insert_self _ _
  have hj : j ≤ 3 := readoutEightEarlierDegree_le_three P.adjacent.symm
    (fun h ↦ Finset.disjoint_left.mp hR h hLmem) (hDegree _)
  let block := ReadoutEightCoreBlock.dimer P (P.earlierBoundary R) i j hL hOrder hj
    (P.earlierBoundary_card_at R hR 0) (P.earlierBoundary_card_at R hR 1)
    (fun e he v hv ↦ P.earlierBoundary_closed R hR e he v hv)
  refine ⟨block, ?_, rfl⟩
  have h := readoutEightInducedEdgeCount_union_le_earlier (G := G) R P.sites
  have hA := readoutEightInducedEdgeCount_pair_le (G := G) P.left P.right
  have hS : (∑ v ∈ P.sites, readoutEightEarlierDegree G R v) = i + j := by
    simp [ReadoutGraphDimer.sites, Finset.sum_insert, G.ne_of_adj P.adjacent, i, j]
  rw [hS] at h
  change readoutEightInducedEdgeCount G (R ∪ P.sites) ≤ readoutEightInducedEdgeCount G R + (i + j + 1)
  change readoutEightInducedEdgeCount G P.sites ≤ 1 at hA
  omega

end PEPSProofs.ReadoutBorn
