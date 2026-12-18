import PEPSProofs.ReadoutDeletionEightCostSingleton
import PEPSProofs.ReadoutDeletionNearHalfPlan

/-! Every site outside the selected core but in the closed support
neighborhood has a neighbor already removed by the core. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {V : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- A concrete plan of rate-two singleton deletions. Its charge
depends only on the number of sites left for this phase. -/
theorem readoutEight_leaf_plan (hD : 6 ≤ D) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (R U L : Finset V) (hRU : Disjoint R U)
    (hTr : ∀ v ∈ L, h v = none) (hAdj : ∀ v ∈ L, ∃ w ∈ R, G.Adj v w) :
    ∃ plan : ReadoutCutRatioPlan (G := G) (D := D) q h 2 U L,
      plan.cost = (ENNReal.ofReal (131 / 100 : ℝ)) ^ L.card := by
  classical
  induction L using Finset.induction_on generalizing U with
  | empty => exact ⟨.done _, (pow_zero _).symm⟩
  | @insert v L hv ih =>
    obtain ⟨w, hw, hW⟩ := hAdj v (Finset.mem_insert_self _ _)
    obtain ⟨S, hS', hS⟩ := readoutEightClosedLegs_adj R hw hW
    let T := U \ {v}
    have hRT : Disjoint R T := hRU.mono_right Finset.sdiff_subset
    obtain ⟨tail, hTail⟩ := ih T hRT
      (fun u hu ↦ hTr u (Finset.mem_insert_of_mem hu))
      (fun u hu ↦ hAdj u (Finset.mem_insert_of_mem hu))
    let K := ENNReal.ofReal (131 / 100 : ℝ)
    have hBlock : ReadoutCutRatioMoment (G := G) (D := D) {v} q h U T 2 K :=
      readoutCut_traced_leaf_moment hD hq hq₁ h U v (hTr v (Finset.mem_insert_self _ _)) R hRU S hS hS'
    have hVL : Disjoint ({v} : Finset V) L := by simpa
    rw [← Finset.singleton_union]
    refine ⟨.delete hVL K hBlock tail, ?_⟩
    rw [ReadoutCutRatioPlan.cost, hTail, Finset.singleton_union, Finset.card_insert_of_notMem hv, pow_succ']

/-- The order-two bound for the exact cut left after core removal. -/
theorem readoutEight_leaf_moment (hD : 6 ≤ D) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (h : V → Option (Fin 2)) (U S C : Finset V) (hSC : S ⊆ C) (hCU : Disjoint C U)
    (hTr : ∀ v ∈ closedSupportNeighborhood G S \ C, h v = none) :
    ReadoutCutRatioMoment (G := G) (D := D) (closedSupportNeighborhood G S \ C)
      q h U (U \ (closedSupportNeighborhood G S \ C)) 2
      ((ENNReal.ofReal (131 / 100 : ℝ)) ^ (closedSupportNeighborhood G S \ C).card) := by
  have hAdj (v : V) (hv : v ∈ closedSupportNeighborhood G S \ C) : ∃ w ∈ C, G.Adj v w := by
    obtain ⟨hW, hvC⟩ := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp hW with hS | hRing
    · exact (hvC (hSC hS)).elim
    · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hRing
      exact ⟨w, hSC hw, ((G.mem_neighborFinset w v).mp (Finset.mem_sdiff.mp hvw).1).symm⟩
  obtain ⟨plan, hCost⟩ := readoutEight_leaf_plan hD hq hq₁ h C U _ hCU hTr hAdj
  rw [← hCost]
  exact readoutCutRatioPlan_moment hq hq₁ (by omega : D ≠ 0) h (by norm_num) plan

end PEPSProofs.ReadoutBorn
