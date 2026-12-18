import PEPSProofs.ReadoutDeletionEightPlanPlaquetteStep
import TNLean.PEPS.TorusLatticeGraph

/-! The native torus contains the plaquettes used for the manuscript's
growth. Closing their available sides propagates along every occupied
edge, including a turn or two collinear occupied edges. -/

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj torusHorizontalNeighbor torusVerticalNeighbor)

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem readoutEight_mem_neighborhood_of_adj (S : Finset V) {x y : V}
    (hx : x ∈ S) (hxy : G.Adj x y) : y ∈ closedSupportNeighborhood G S := by
  by_cases hy : y ∈ S
  · exact Finset.mem_union_left _ hy
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩⟩)

theorem ReadoutEightPlaquette.in_neighborhood_ab (P : ReadoutEightPlaquette G) (S : Finset V)
    (ha : P.a ∈ S) (hb : P.b ∈ S) : P.sites ⊆ closedSupportNeighborhood G S := by
  intro w hw
  simp only [ReadoutEightPlaquette.sites, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Finset.mem_union_left _ ha
  · exact Finset.mem_union_left _ hb
  · exact readoutEight_mem_neighborhood_of_adj S hb P.bc
  · exact readoutEight_mem_neighborhood_of_adj S ha P.da.symm

theorem ReadoutEightPlaquette.in_neighborhood_ad (P : ReadoutEightPlaquette G) (S : Finset V)
    (ha : P.a ∈ S) (hd : P.d ∈ S) : P.sites ⊆ closedSupportNeighborhood G S := by
  intro w hw
  simp only [ReadoutEightPlaquette.sites, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Finset.mem_union_left _ ha
  · exact readoutEight_mem_neighborhood_of_adj S ha P.ab
  · exact readoutEight_mem_neighborhood_of_adj S hd P.cd.symm
  · exact Finset.mem_union_left _ hd

omit [Fintype V] [DecidableRel G.Adj] in
private theorem readoutEightPlaquette_d_mem (P : ReadoutEightPlaquette G) : P.d ∈ P.sites := by
  simp [ReadoutEightPlaquette.sites]

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

private def torusPlaquetteOffset (d : Fin 4) : TorusVertex L L :=
  ![(1, 0), (0, 1), (-1, 0), (0, -1)] d

private theorem torusPlaquetteOffset_adj (v : TorusVertex L L) (i : Fin 4) :
    (torusGraph L L).Adj v (v + torusPlaquetteOffset i) := by
  fin_cases i <;>
    simp [torusPlaquetteOffset, torusGraph_adj, torusHorizontalNeighbor, torusVerticalNeighbor]

private theorem torusAdj_eq_plaquetteOffset {v w : TorusVertex L L} (h : (torusGraph L L).Adj v w) :
    ∃ i : Fin 4, w = v + torusPlaquetteOffset i := by
  rw [torusGraph_adj, torusHorizontalNeighbor, torusVerticalNeighbor] at h
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · exact ⟨0, Prod.ext (by simpa [torusPlaquetteOffset] using hx.symm)
      (by simpa [torusPlaquetteOffset] using hy.symm)⟩
  · exact ⟨2, Prod.ext (by simpa [torusPlaquetteOffset, sub_eq_add_neg] using eq_sub_iff_add_eq.mpr hx)
      (by simpa [torusPlaquetteOffset] using hy.symm)⟩
  · exact ⟨1, Prod.ext (by simpa [torusPlaquetteOffset] using hx.symm)
      (by simpa [torusPlaquetteOffset] using hy.symm)⟩
  · exact ⟨3, Prod.ext (by simpa [torusPlaquetteOffset] using hx.symm)
      (by simpa [torusPlaquetteOffset, sub_eq_add_neg] using eq_sub_iff_add_eq.mpr hy)⟩

private def torusOrientedPlaquette (v : TorusVertex L L) (i j : Fin 4)
    (hij : i.val % 2 ≠ j.val % 2) : ReadoutEightPlaquette (torusGraph L L) where
  a := v
  b := v + torusPlaquetteOffset i
  c := v + torusPlaquetteOffset i + torusPlaquetteOffset j
  d := v + torusPlaquetteOffset j
  ab := torusPlaquetteOffset_adj v i
  bc := torusPlaquetteOffset_adj _ j
  cd := by
    rw [add_right_comm v (torusPlaquetteOffset i) (torusPlaquetteOffset j)]
    exact (torusPlaquetteOffset_adj (v + torusPlaquetteOffset j) i).symm
  da := (torusPlaquetteOffset_adj v j).symm
  ac := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim |
        simp [torusPlaquetteOffset, Prod.ext_iff, one_ne_zero]
  bd := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim |
        simp [torusPlaquetteOffset, Prod.ext_iff, one_ne_zero]

/-- Every occupied edge is contained in a seed square entirely in
the closed support neighborhood. -/
theorem readoutEight_torus_seed_plaquette (S : Finset (TorusVertex L L))
    {u v : TorusVertex L L} (hu : u ∈ S) (hv : v ∈ S) (hAdj : (torusGraph L L).Adj u v) :
    ∃ P : ReadoutEightPlaquette (torusGraph L L), P.a = u ∧ P.b = v ∧
      P.sites ⊆ closedSupportNeighborhood (torusGraph L L) S := by
  obtain ⟨i, rfl⟩ := torusAdj_eq_plaquetteOffset hAdj
  have hAxis : ∀ i : Fin 4, ∃ j : Fin 4, i.val % 2 ≠ j.val % 2 := by decide
  obtain ⟨j, hij⟩ := hAxis i
  let P := torusOrientedPlaquette u i j hij
  exact ⟨P, rfl, rfl, P.in_neighborhood_ab S hu hv⟩

/-- With a known occupied edge at a site, plaquette growth also
reaches its next occupied neighbor. A collinear continuation uses
the common perpendicular side of two plaquettes. -/
theorem readoutEight_torus_plaquette_propagate (S R : Finset (TorusVertex L L))
    (hGrow : ∀ P : ReadoutEightPlaquette (torusGraph L L),
      P.sites ⊆ closedSupportNeighborhood (torusGraph L L) S → P.a ∈ R → P.b ∈ R → P.sites ⊆ R)
    {u v w : TorusVertex L L} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (huv : (torusGraph L L).Adj u v) (huw : (torusGraph L L).Adj u w)
    (huR : u ∈ R) (hvR : v ∈ R) : w ∈ R := by
  obtain ⟨i, rfl⟩ := torusAdj_eq_plaquetteOffset huv
  obtain ⟨j, rfl⟩ := torusAdj_eq_plaquetteOffset huw
  by_cases h : i.val % 2 = j.val % 2
  · have hAxis : ∀ i j : Fin 4, i.val % 2 = j.val % 2 →
        ∃ k : Fin 4, i.val % 2 ≠ k.val % 2 ∧ k.val % 2 ≠ j.val % 2 := by decide
    obtain ⟨k, hik, hkj⟩ := hAxis i j h
    let P := torusOrientedPlaquette u i k hik
    have hP : P.sites ⊆ R := hGrow P (P.in_neighborhood_ab S hu hv) huR hvR
    have hk : u + torusPlaquetteOffset k ∈ R := hP (readoutEightPlaquette_d_mem P)
    let P' := torusOrientedPlaquette u k j hkj
    exact hGrow P' (P'.in_neighborhood_ad S hu hw) huR hk (readoutEightPlaquette_d_mem P')
  · let P := torusOrientedPlaquette u i j h
    exact hGrow P (P.in_neighborhood_ab S hu hv) huR hvR (readoutEightPlaquette_d_mem P)

end PEPSProofs.ReadoutBorn
