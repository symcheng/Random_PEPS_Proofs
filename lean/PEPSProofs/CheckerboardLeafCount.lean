import PEPSProofs.ReadoutContourCountFiniteDDilationTorusStep
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Independent-site packing for the two-hole and direct Born estimates.
This count does not use any contour series certificate. -/

open TNLean.PEPS (TorusVertex torusGraph)

noncomputable section

namespace PEPSProofs.ReadoutBorn

/-- Each unmeasured leaf has at least three outgoing edges.
Keeping both ends of the count saves six ports per such leaf. -/
theorem checkerboard_leafCount {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]
    {K : Finset (TorusVertex L L)} (hK : ∀ u ∈ K, ∀ w ∈ K, ¬(torusGraph L L).Adj u w)
    (S : Finset (TorusVertex L L)) :
    let G := torusGraph L L
    let T := S \ K
    let e := (T.filter fun w ↦ supportDegree G S w ≤ 1).card
    2 * (closedSupportNeighborhood G S ∩ K).card + 2 * S.card ≤
      6 * T.card + supportBoundaryCount G S ∧ 3 * e ≤ supportBoundaryCount G S ∧ 4 * S.card + 6 * e ≤ 8 * T.card + supportBoundaryCount G S := by
  intro G T e
  let R := S ∩ K
  let out := fun w : TorusVertex L L ↦ (G.neighborFinset w \ S).card
  have hdeg (u : TorusVertex L L) : (G.neighborFinset u).card = 4 := torus_degree_four u
  have port (w) : out w + supportDegree G S w = 4 := by
    have he : S.filter (G.Adj w) = G.neighborFinset w ∩ S := by
      ext t
      simp [and_comm]
    unfold out
    rw [supportDegree, he, Finset.card_sdiff_add_card_inter, hdeg]
  have hc : 4 * R.card = (∑ u ∈ R, out u) + ∑ w ∈ T, (R.bipartiteBelow G.Adj w).card := by
    calc
      _ = ∑ u ∈ R, ((G.neighborFinset u \ S).card + (T.bipartiteAbove G.Adj u).card) := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro u hu
        have he : T.bipartiteAbove G.Adj u = G.neighborFinset u ∩ S := by
          ext w
          simp only [T, Finset.mem_bipartiteAbove, Finset.mem_sdiff, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦
            ⟨⟨h.2, fun hw ↦ hK u (Finset.mem_inter.mp hu).2 w hw h.1⟩, h.1⟩⟩
        rw [he, Finset.card_sdiff_add_card_inter, hdeg]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have hb : (∑ w ∈ R, out w) + (∑ w ∈ T, out w) = supportBoundaryCount G S :=
    Finset.sum_inter_add_sum_sdiff S K out
  have hl : 3 * e ≤ ∑ w ∈ T, out w := by
    let E := T.filter fun w ↦ supportDegree G S w ≤ 1
    calc
      _ = ∑ _w ∈ E, (3 : ℕ) := by simp [e, E, mul_comm]
      _ ≤ ∑ w ∈ E, out w := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have h := (Finset.mem_filter.mp hw).2
        have hp := port w
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have ht : (∑ w ∈ T, out w) + (∑ w ∈ T, (R.bipartiteBelow G.Adj w).card) ≤ 4 * T.card := by
    rw [← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    apply le_trans _ (port w).le
    apply Nat.add_le_add le_rfl
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hu, ha⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).1, ha.symm⟩
  have he : T.card + R.card = S.card := Finset.card_sdiff_add_card_inter S K
  have hN : (closedSupportNeighborhood G S ∩ K).card ≤ R.card + ∑ w ∈ T, out w := by
    have hsub : closedSupportNeighborhood G S ∩ K ⊆ R ∪
        T.biUnion (fun w ↦ G.neighborFinset w \ S) := by
      intro u hu
      obtain ⟨hu, huK⟩ := Finset.mem_inter.mp hu
      rcases Finset.mem_union.mp hu with hs | hs
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs, huK⟩)
      obtain ⟨w, hw, hadj⟩ := Finset.mem_biUnion.mp hs
      have hnot : w ∉ K := fun hk ↦ hK w hk u huK
        ((G.mem_neighborFinset w u).mp (Finset.mem_sdiff.mp hadj).1)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_sdiff.mpr ⟨hw, hnot⟩, hadj⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  constructor
  · omega
  constructor <;> omega

end PEPSProofs.ReadoutBorn
