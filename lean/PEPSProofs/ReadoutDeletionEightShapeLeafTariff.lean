import PEPSProofs.ReadoutDeletionEightShapePerimeter

/-! A true leaf outside the core contributes exactly two to the dilation
perimeter. This converts the core exponent to the window tariff. -/

open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem contacts_comm (R T : Finset V) :
    (∑ r ∈ R, (G.neighborFinset r ∩ T).card) = ∑ t ∈ T, (G.neighborFinset t ∩ R).card := by
  have h (U : Finset V) (v : V) : (G.neighborFinset v ∩ U).card =
      ∑ u ∈ U, if G.Adj v u then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext u
    simp [and_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ if_congr (G.adj_comm w v) rfl rfl

private theorem outward_split (R T : Finset V) (hRT : Disjoint R T) (v : V) :
    (G.neighborFinset v \ (R ∪ T)).card + (G.neighborFinset v ∩ T).card =
      (G.neighborFinset v \ R).card := by
  have hDiff : (G.neighborFinset v \ R) \ T = G.neighborFinset v \ (R ∪ T) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hInter : (G.neighborFinset v \ R) ∩ T = G.neighborFinset v ∩ T := by
    ext x
    have h : x ∈ T → x ∉ R := fun ht hr ↦ Finset.disjoint_left.mp hRT hr ht
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← hDiff, ← hInter]
  exact Finset.card_sdiff_add_card_inter _ _

/-- The perimeter decreases by two for each bond internalized when
joining two disjoint vertex sets. -/
theorem readoutEight_boundary_union_add_contacts (R T : Finset V) (hRT : Disjoint R T) :
    supportBoundaryCount G (R ∪ T) + 2 * (∑ t ∈ T, (G.neighborFinset t ∩ R).card) =
      supportBoundaryCount G R + supportBoundaryCount G T := by
  let W := R ∪ T
  have hR :
      (∑ v ∈ R, (G.neighborFinset v \ W).card) + (∑ v ∈ R, (G.neighborFinset v ∩ T).card) =
        supportBoundaryCount G R := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ outward_split G R T hRT v
  have hT :
      (∑ v ∈ T, (G.neighborFinset v \ W).card) + (∑ v ∈ T, (G.neighborFinset v ∩ R).card) =
        supportBoundaryCount G T := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [show W = T ∪ R by exact Finset.union_comm _ _]
      exact outward_split G T R hRT.symm v
  rw [contacts_comm G R T] at hR
  change (∑ v ∈ R ∪ T, (G.neighborFinset v \ W).card) + _ = _
  rw [Finset.sum_union hRT]
  omega

/-- Every removed vertex has exactly one neighbor in the closed
neighborhood. Since the core contains the occupied support, that
neighbor belongs to the core. -/
theorem readoutEight_boundary_core_add_leaves (S C : Finset V)
    (hSC : S ⊆ C) (hCW : C ⊆ closedSupportNeighborhood G S)
    (hDegree : ∀ v, G.degree v = 4)
    (hLeaves : ∀ v ∈ closedSupportNeighborhood G S \ C,
      (G.neighborFinset v ∩ closedSupportNeighborhood G S).card = 1) :
    supportBoundaryCount G C + 2 * (closedSupportNeighborhood G S \ C).card =
      supportBoundaryCount G (closedSupportNeighborhood G S) := by
  let W := closedSupportNeighborhood G S
  let T := W \ C
  have hDisj : Disjoint C T := Finset.disjoint_sdiff
  have hJoin : C ∪ T = W := Finset.union_sdiff_of_subset hCW
  have hNeighbor (t : V) (ht : t ∈ T) : ∃ v ∈ C, G.neighborFinset t ∩ W = {v} := by
    rcases (mem_closedSupportNeighborhood_iff G).1 (Finset.mem_sdiff.mp ht).1 with hS | ⟨v, hv, hAdj⟩
    · exact False.elim ((Finset.mem_sdiff.mp ht).2 (hSC hS))
    · have hT := hLeaves t ht
      change (G.neighborFinset t ∩ W).card = 1 at hT
      obtain ⟨u, hU⟩ := Finset.card_eq_one.mp hT
      have hVW : v ∈ G.neighborFinset t ∩ W :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t v).2 hAdj.symm, hCW (hSC hv)⟩
      have he : v = u := by simpa only [hU, Finset.mem_singleton] using hVW
      exact ⟨v, hSC hv, he ▸ hU⟩
  have hContact (t : V) (ht : t ∈ T) : (G.neighborFinset t ∩ C).card = 1 := by
    obtain ⟨v, hv, hSingle⟩ := hNeighbor t ht
    have hEq : G.neighborFinset t ∩ C = {v} := by
      ext x
      constructor
      · intro hx
        have hMem := Finset.mem_inter.mp hx
        have hw : x ∈ G.neighborFinset t ∩ W := Finset.mem_inter.mpr ⟨hMem.1, hCW hMem.2⟩
        rwa [hSingle] at hw
      · intro hx
        obtain rfl := Finset.mem_singleton.mp hx
        have hMem : x ∈ G.neighborFinset t ∩ W := by simp [hSingle]
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hMem).1, hv⟩
    rw [hEq, Finset.card_singleton]
  have hOut (t : V) (ht : t ∈ T) : (G.neighborFinset t \ T).card = 4 := by
    obtain ⟨v, hv, hSingle⟩ := hNeighbor t ht
    have hNone : G.neighborFinset t ∩ T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hMem := Finset.mem_inter.mp hx
      have hW : x ∈ G.neighborFinset t ∩ W :=
        Finset.mem_inter.mpr ⟨hMem.1, (Finset.mem_sdiff.mp hMem.2).1⟩
      have he : x = v := by simpa only [hSingle, Finset.mem_singleton] using hW
      exact (Finset.mem_sdiff.mp hMem.2).2 (he.symm ▸ hv)
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset t) T
    rwa [hNone, Finset.card_empty, add_zero, SimpleGraph.card_neighborFinset_eq_degree, hDegree] at h
  have hB : supportBoundaryCount G T = 4 * T.card := by
    unfold supportBoundaryCount
    rw [Finset.sum_congr rfl hOut]
    simp [mul_comm]
  have hC : (∑ t ∈ T, (G.neighborFinset t ∩ C).card) = T.card := by
    rw [Finset.sum_congr rfl hContact]
    simp
  have h := readoutEight_boundary_union_add_contacts G C T hDisj
  rw [hJoin, hB, hC] at h
  change supportBoundaryCount G C + 2 * T.card = supportBoundaryCount G W
  omega

end Graph

end PEPSProofs.ReadoutBorn
