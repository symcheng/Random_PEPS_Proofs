import PEPSProofs.ReadoutContourCountFiniteDDilation

/-! The sharp dilation bound gives the manuscript's finite-D budget
for one-predecessor deletions of the closed support neighborhood. -/

open TNLean.PEPS (TorusVertex torusGraph)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

private theorem closedSupportNeighborhood_connected_of_root {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : S)
    (hS : (G.induce (S : Set V)).Connected) :
    (G.induce (closedSupportNeighborhood G S : Set V)).Connected := by
  let W := closedSupportNeighborhood G S
  let inclusion : G.induce (S : Set V) →g G.induce (W : Set V) :=
    ⟨fun u ↦ ⟨u.val, (mem_closedSupportNeighborhood_iff G).mpr (Or.inl u.property)⟩, fun {_ _} e ↦ e⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := G.induce (W : Set V))).mpr ⟨inclusion r, ?_⟩
  intro v
  rcases (mem_closedSupportNeighborhood_iff G).mp v.property with hv | ⟨u, hu, hadj⟩
  · exact (hS.preconnected r ⟨v.val, hv⟩).map inclusion
  · have hEdge : (G.induce (W : Set V)).Adj (inclusion ⟨u, hu⟩) v := hadj
    exact ((hS.preconnected r ⟨u, hu⟩).map inclusion).trans hEdge.reachable

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

/-- In the lifted order on `N[S]`, there are at most `b/2 + 4 + 12*n/L`
one-predecessor steps. The budget is stated with integer arithmetic. -/
theorem torus_closedNeighborhood_rootedDeletionPeeling (S : Finset (TorusVertex L L)) (r : S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) :
    let W := closedSupportNeighborhood (torusGraph L L) S
    ∃ (J : SimpleGraph (TorusVertex L L)) (dec : DecidableRel J.Adj) (k : ℕ),
      J ≤ torusGraph L L ∧ @RootedPeeling _ _ J dec r.val W k ∧
      2 * k * L ≤ (supportBoundaryCount (torusGraph L L) S + 8) * L + 24 * S.card := by
  let G := torusGraph L L
  let W := closedSupportNeighborhood G S
  let rW : W := ⟨r.val, (mem_closedSupportNeighborhood_iff G).mpr (Or.inl r.property)⟩
  obtain ⟨J, dec, k, hJ, hp, hk⟩ := torus_rootedDeletionPeeling W rW (closedSupportNeighborhood_connected_of_root G S r hS)
  refine ⟨J, dec, k, hJ, hp, ?_⟩
  have hPer := torus_closedNeighborhood_perimeter_mul_le S r hS
  have hCard := closedSupportNeighborhood_card_le_five_mul G S torus_degree_four
  change W.card ≤ 5 * S.card at hCard
  change supportBoundaryCount G W * L ≤ (supportBoundaryCount G S + 8) * L + 4 * S.card at hPer
  change (2 * k + 4) * L ≤ supportBoundaryCount G W * L + 4 * W.card at hk
  change 2 * k * L ≤ (supportBoundaryCount G S + 8) * L + 24 * S.card
  rw [Nat.add_mul (2 * k) 4 L] at hk
  omega

end PEPSProofs.ReadoutBorn
