import PEPSProofs.ReadoutContourCountCompactLift
import PEPSProofs.FiveFullTorusBridge

/-! The planar image can gain two perimeter edges per lost internal
torus edge, including for supports that wind around the torus. -/

open ManyBody (Edge SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj)
open TNLean.PEPS (TorusVertex torusGraph)
open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

private theorem degree_add_outward {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : S) :
    (G.neighborFinset v.val \ S).card + (G.induce (S : Set V)).degree v = G.degree v.val := by
  classical
  have hInt : ((G.induce (S : Set V)).neighborFinset v).map (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V) =
      G.neighborFinset v.val ∩ S := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (((G.induce _).mem_neighborFinset _ _).mp hb), b.property⟩
    · intro ha
      obtain ⟨he, hb⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_map.mpr ⟨⟨a, hb⟩, ((G.induce _).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp he), rfl⟩
  have hCard := congrArg Finset.card hInt
  rw [Finset.card_map] at hCard
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, hCard]
  exact Finset.card_sdiff_add_card_inter _ _

theorem supportBoundaryCount_add_twice_internal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    supportBoundaryCount G S + 2 * (G.induce (S : Set V)).edgeFinset.card = ∑ v ∈ S, G.degree v := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold supportBoundaryCount
  rw [← Finset.sum_attach S (fun v ↦ (G.neighborFinset v \ S).card), ← Finset.sum_attach S (fun v ↦ G.degree v)]
  calc
    _ = ∑ v : S, ((G.neighborFinset v.val \ S).card + (G.induce (S : Set V)).degree v) := by
      simp only [Finset.sum_add_distrib, Finset.univ_eq_attach S]
      rfl
    _ = _ := by
      rw [Finset.univ_eq_attach S]
      exact Finset.sum_congr rfl fun v _ ↦ degree_add_outward G S v

/-- A padded occupied cell has at most four neighbors in the finite box. -/
theorem squareDegree_le_of_padding {w h : ℕ} (S : Finset (SquareLatticeVertex w h))
    (hPad : HasCellPadding S) {a : SquareLatticeVertex w h} (ha : a ∈ S) :
    (squareLatticeGraph w h).degree a ≤ 4 := by
  classical
  obtain ⟨hx, hx', hy, hy'⟩ := hPad a ha
  let left : SquareLatticeVertex w h := (⟨a.1.val - 1, by omega⟩, a.2)
  let right : SquareLatticeVertex w h := (⟨a.1.val + 1, hx'⟩, a.2)
  let down : SquareLatticeVertex w h := (a.1, ⟨a.2.val - 1, by omega⟩)
  let up : SquareLatticeVertex w h := (a.1, ⟨a.2.val + 1, hy'⟩)
  let ns := [left, right, down, up]
  have hSub : (squareLatticeGraph w h).neighborFinset a ⊆ ns.toFinset := by
    intro b hb
    have he := ((squareLatticeGraph w h).mem_neighborFinset _ _).mp hb
    rw [squareLatticeGraph_adj] at he
    rcases he with ⟨heq, hs | hs⟩ | ⟨heq, hs | hs⟩
    · have hB : b = right := Prod.ext (Fin.ext hs.symm) heq.symm
      simp [ns, hB]
    · have hB : b = left := Prod.ext (Fin.ext (show b.1.val = a.1.val - 1 by omega)) heq.symm
      simp [ns, hB]
    · have hB : b = up := Prod.ext heq.symm (Fin.ext hs.symm)
      simp [ns, hB]
    · have hB : b = down := Prod.ext heq.symm (Fin.ext (show b.2.val = a.2.val - 1 by omega))
      simp [ns, hB]
  exact (Finset.card_le_card hSub).trans (List.toFinset_card_le ns)

variable {L w h : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

omit [Fact (2 < L)] in
/-- The sparse planar lift retains all internal torus edges other than the
actual adjacencies lost at the seams. -/
theorem torus_internalEdges_le_box_add_lost (S : Finset (TorusVertex L L))
    (B : Finset (SquareLatticeVertex w h)) (f : S → ℤ × ℤ) (lift : S ≃ B)
    (hf : ∀ a, integerTorusProjection (f a) = a.val)
    (hAdj : ∀ a b, (squareLatticeGraph w h).Adj (lift a).val (lift b).val ↔ integerSquareGraph.Adj (f a) (f b)) :
    ((torusGraph L L).induce (S : Set (TorusVertex L L))).edgeFinset.card ≤
      ((squareLatticeGraph w h).induce (B : Set (SquareLatticeVertex w h))).edgeFinset.card +
      (lostIntegerLiftEdges S f).card := by
  classical
  let T := (torusGraph L L).induce (S : Set (TorusVertex L L))
  let H := (squareLatticeGraph w h).induce (B : Set (SquareLatticeVertex w h))
  let P := H.comap lift
  have hPT : P ≤ T := by
    intro a b he
    have h := integerSquareGraph_adj_projection (L := L) ((hAdj a b).mp he)
    rw [hf a, hf b] at h
    exact h
  have hCard : P.edgeFinset.card = H.edgeFinset.card := (SimpleGraph.Iso.comap lift H).card_edgeFinset_eq
  let lost := T.edgeFinset \ P.edgeFinset
  let project := Sym2.map (Subtype.val : S → TorusVertex L L)
  let toSym (e : Edge (torusGraph L L)) : Sym2 (TorusVertex L L) := s(e.val.1, e.val.2)
  have hSubset : lost.image project ⊆ (lostIntegerLiftEdges S f).image toSym := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, b⟩ := p
    obtain ⟨heT, heNot⟩ := Finset.mem_sdiff.mp hp
    have hadj : (torusGraph L L).Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp heT
    have hNot : ¬integerSquareGraph.Adj (f a) (f b) := fun h ↦ heNot
      (SimpleGraph.mem_edgeFinset.mpr (show P.Adj a b from (hAdj a b).mpr h))
    refine Finset.mem_image.mpr ⟨Edge.ofAdj hadj, ?_, ?_⟩
    · unfold lostIntegerLiftEdges
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Edge.ofAdj_endpoints hadj with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
      · refine ⟨he₁.symm ▸ a.property, he₂.symm ▸ b.property, ?_⟩
        have ha : (⟨_, he₁.symm ▸ a.property⟩ : S) = a := Subtype.ext he₁
        have hb : (⟨_, he₂.symm ▸ b.property⟩ : S) = b := Subtype.ext he₂
        rw [ha, hb]
        exact hNot
      · refine ⟨he₁.symm ▸ b.property, he₂.symm ▸ a.property, ?_⟩
        have ha : (⟨_, he₁.symm ▸ b.property⟩ : S) = b := Subtype.ext he₁
        have hb : (⟨_, he₂.symm ▸ a.property⟩ : S) = a := Subtype.ext he₂
        rw [ha, hb]
        exact fun h ↦ hNot h.symm
    · rcases Edge.ofAdj_endpoints hadj with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩ <;>
        simp only [toSym, project, Sym2.map_mk, he₁, he₂]
      exact Sym2.eq_swap
  have hLost : lost.card ≤ (lostIntegerLiftEdges S f).card := by
    rw [← Finset.card_image_of_injective lost (Sym2.map.injective Subtype.val_injective)]
    exact (Finset.card_le_card hSubset).trans Finset.card_image_le
  have hDiff := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hPT)
  change lost.card + P.edgeFinset.card = T.edgeFinset.card at hDiff
  change T.edgeFinset.card ≤ H.edgeFinset.card + (lostIntegerLiftEdges S f).card
  omega

/-- Every lost internal edge raises the perimeter by at most two. -/
theorem boxPerimeter_charge_of_sparse_lift (S : Finset (TorusVertex L L))
    (B : Finset (SquareLatticeVertex w h)) (hPad : HasCellPadding B)
    (f : S → ℤ × ℤ) (lift : S ≃ B)
    (hf : ∀ a, integerTorusProjection (f a) = a.val)
    (hAdj : ∀ a b, (squareLatticeGraph w h).Adj (lift a).val (lift b).val ↔ integerSquareGraph.Adj (f a) (f b)) :
    supportBoundaryCount (squareLatticeGraph w h) B ≤
      supportBoundaryCount (torusGraph L L) S + 2 * (lostIntegerLiftEdges S f).card := by
  have hSCard : S.card = B.card := by simpa only [Fintype.card_coe] using Fintype.card_congr lift
  have hInternal := torus_internalEdges_le_box_add_lost S B f lift hf hAdj
  have hTorus := supportBoundaryCount_add_twice_internal (torusGraph L L) S
  have hBox := supportBoundaryCount_add_twice_internal (squareLatticeGraph w h) B
  rw [show (∑ v ∈ S, (torusGraph L L).degree v) = 4 * S.card by simp [torus_degree_four, Nat.mul_comm]] at hTorus
  have hBoxBound : ∑ v ∈ B, (squareLatticeGraph w h).degree v ≤ 4 * B.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := B) (fun _ ha ↦ squareDegree_le_of_padding B hPad ha)
  omega

end PEPSProofs.ReadoutBorn
