import PEPSProofs.ReadoutDeletionTorusOrder
import PEPSProofs.ReadoutDeletionSeedOrder
import PEPSProofs.ReadoutComponentFibers

/-! Construct both native readout denominator orders on the actual closed
neighborhood. The mixed order starts outside the comparison region, and
the full order starts with an induced path seed. -/

open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem componentExterior_compl_eq_closedSupport (S : Finset V) :
    (componentExterior G S)ᶜ = closedSupportNeighborhood G S := by
  classical
  ext x
  rw [Finset.mem_compl, mem_componentExterior, closedSupportNeighborhood, Finset.mem_union]
  constructor
  · intro h
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · right
      obtain ⟨v, hv, hxv⟩ : ∃ v ∈ S, G.Adj v x := by
        by_contra! hn
        exact h ⟨hx, hn⟩
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxv, hx⟩⟩
  · rintro (hx | hx) ⟨hS, hAdj⟩
    · exact hS hx
    · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
      exact hAdj v hv ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hxv).1)

theorem closedSupportNeighborhood_connected (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) :
    (G.induce (closedSupportNeighborhood G S : Set V)).Connected := by
  let W := closedSupportNeighborhood G S
  let hom : G.induce (S : Set V) →g G.induce (W : Set V) :=
    ⟨fun v ↦ ⟨v.val, Finset.mem_union_left _ v.property⟩, fun h ↦ h⟩
  obtain ⟨r, hr⟩ := (SimpleGraph.connected_iff_exists_forall_reachable (G.induce (S : Set V))).mp hS
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G.induce (W : Set V))).mpr
  refine ⟨hom r, fun w ↦ ?_⟩
  rcases Finset.mem_union.mp w.property with hw | hw
  · exact (hr ⟨w.val, hw⟩).map hom
  · obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp hw
    have hAdj : (G.induce (W : Set V)).Adj (hom ⟨v, hv⟩) w :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hwv).1
    exact ((hr ⟨v, hv⟩).map hom).trans hAdj.reachable

private theorem rootedPeeling_change_decEq {A : Type*} {d₁ d₂ : DecidableEq A}
    {J : SimpleGraph A} [DecidableRel J.Adj] {r : A} {S : Finset A} {n : ℕ}
    (p : @RootedPeeling A d₁ J _ r S n) : @RootedPeeling A d₂ J _ r S n := by
  have he : d₁ = d₂ := Subsingleton.elim _ _
  subst d₂
  exact p

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)] [LinearOrder (TorusVertex L L)]

set_option maxHeartbeats 1600000 in
/-- Both deletion orders on the original torus. Their site counts and
one-closed-leg counts use the actual closed neighborhood perimeter. -/
theorem torusReadout_nativeDeletionOrders (L4 : 4 ≤ L)
    (S B : Finset (TorusVertex L L)) (r : TorusVertex L L) (hr : r ∈ S)
    (hS : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected) (hSB : ¬ S ⊆ B)
    {D : ℕ} (hD : 5 ≤ D) :
    letI : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
    let Q := torusGraph L L
    let W := closedSupportNeighborhood Q S
    let E := componentExterior Q S
    ∃ (P : SeedGraphPath (G := Q)), P.sites ⊆ W ∧
      ∃ (full : NativeDeletionPlan Q D ((Finset.univ : Finset (TorusVertex L L)) \ P.sites) E)
        (mixed : NativeDeletionPlan Q D B (B ∩ E)),
         full.siteCount ≤ W.card - 3 ∧ mixed.siteCount ≤ W.card ∧
         (2 * full.oneLegCount + 4) * L ≤ supportBoundaryCount Q W * L + 4 * W.card ∧
         (2 * mixed.oneLegCount + 4) * L ≤ supportBoundaryCount Q W * L + 4 * W.card := by
  intro Q W E
  let _ : DecidableEq (TorusVertex L L) := LinearOrder.toDecidableEq
  have hConn : (Q.induce (W : Set (TorusVertex L L))).Connected := closedSupportNeighborhood_connected (G := torusGraph L L) S hS
  have hrW : r ∈ W := Finset.mem_union_left _ hr
  obtain ⟨r', hr'S, hr'B⟩ : ∃ u ∈ S, u ∉ B := by
    by_contra! h
    exact hSB h
  have hr'W : r' ∈ W := Finset.mem_union_left _ hr'S
  have hSize : 3 ≤ W.card := by
    have hSub : Q.neighborFinset r ⊆ W := by
      intro v hv
      by_cases hS : v ∈ S
      · exact Finset.mem_union_left _ hS
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr ⟨hv, hS⟩⟩)
    have hCards := Finset.card_le_card hSub
    change Q.degree r ≤ W.card at hCards
    rw [show Q.degree r = 4 from torus_degree_four r] at hCards
    omega
  obtain ⟨J, decJ, k, hJ, pJ, hK⟩ := torus_rootedDeletionPeeling W ⟨r, hrW⟩ hConn
  let _ : DecidableRel J.Adj := decJ
  obtain ⟨P, hP, full, hFullK, hFullN⟩ := seedDeletionPlan_of_rootedPeeling (D := D) hJ
    (fun _ _ _ ↦ seedTorus_third_endpoint_not_adj L4) (rootedPeeling_change_decEq pJ) hSize hD
  obtain ⟨J', decJ', k', hJ', pJ', hK'⟩ := torus_rootedDeletionPeeling W ⟨r', hr'W⟩ hConn
  let _ : DecidableRel J'.Adj := decJ'
  obtain ⟨mixed, hMixK, hMixN⟩ := deletionPlan_of_rootedPeeling (D := D) hJ' (rootedPeeling_change_decEq pJ') B hr'B hD
  have hWE : W = Eᶜ := (componentExterior_compl_eq_closedSupport (G := Q) S).symm
  have hFullEnd : (Finset.univ : Finset (TorusVertex L L)) \ W = E := by
    ext v
    simp [hWE]
  have hMixedEnd : B \ W = B ∩ E := by
    ext v
    simp [hWE]
  have hDec : TNLean.PEPS.instDecidableEqTorusVertex L L =
      (fun a b : TorusVertex L L ↦ LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  have hBoundary := congrArg (fun d : DecidableEq (TorusVertex L L) ↦
    @supportBoundaryCount (TorusVertex L L) _ d (torusGraph L L) _ W) hDec
  rw [hBoundary] at hK hK'
  refine ⟨P, hP, hFullEnd ▸ full, hMixedEnd ▸ mixed, ?_, ?_, ?_, ?_⟩
  · rw [NativeDeletionPlan.siteCount_cast_end]; exact hFullN
  · rw [NativeDeletionPlan.siteCount_cast_end]; exact hMixN
  · rw [NativeDeletionPlan.oneLegCount_cast_end]
    exact (Nat.mul_le_mul_right L (by omega : 2 * full.oneLegCount + 4 ≤ 2 * k + 4)).trans hK
  · rw [NativeDeletionPlan.oneLegCount_cast_end]
    exact (Nat.mul_le_mul_right L (by omega : 2 * mixed.oneLegCount + 4 ≤ 2 * k' + 4)).trans hK'

end PEPSProofs.ReadoutBorn
