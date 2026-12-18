import PEPSProofs.ReadoutContourCountCycle
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Independent face boundary bits are determined by their values off a
spanning tree of the occupied corner graph. -/

open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

/-- A graph with a connected set of incident vertices has room for at most
one independent binary face color per edge outside a spanning tree. The
boundary of a difference of two colors supplies the distinguishing cycle. -/
theorem readoutEight_faceCard_add_vertices_le_edges
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hSupp : G.support ⊆ (U : Set V)) (hConn : (G.induce (U : Set V)).Connected)
    (boundary : (J → Bool) → SimpleGraph V)
    (difference : (J → Bool) → (J → Bool) → SimpleGraph V)
    (hSub : ∀ x y, difference x y ≤ G)
    (hEven : ∀ x y v, Even (Nat.card ((difference x y).neighborSet v)))
    (hEdge : ∀ x y, x ≠ y → ∃ a b, (difference x y).Adj a b)
    (hDiff : ∀ x y e, e ∈ (difference x y).edgeSet →
      (e ∈ (boundary x).edgeSet ↔ e ∉ (boundary y).edgeSet)) :
    Fintype.card J + U.card ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hT, hTree⟩ := hConn.exists_isTree_le
  let emb : (U : Set V) ↪ V := Function.Embedding.subtype (· ∈ (U : Set V))
  let treeEdges : Finset (Sym2 V) := T.edgeFinset.map emb.sym2Map
  let extra := G.edgeFinset \ treeEdges
  have hTreeMem {a b : (U : Set V)} : s(a.val, b.val) ∈ treeEdges ↔ T.Adj a b := by
    change emb.sym2Map s(a, b) ∈ T.edgeFinset.map emb.sym2Map ↔ _
    exact (Finset.mem_map' emb.sym2Map).trans SimpleGraph.mem_edgeFinset
  have hTreeSub : treeEdges ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨a, b⟩ := ab
    exact SimpleGraph.mem_edgeFinset.mpr (hT (SimpleGraph.mem_edgeFinset.mp hab))
  let encode (x : J → Bool) (e : extra) := decide (e.val ∈ (boundary x).edgeSet)
  have hEncode : Function.Injective encode := by
    intro x y he
    by_contra hxy
    let D := difference x y
    let D' := D.induce (U : Set V)
    have hDSupp : D.support ⊆ (U : Set V) := (support_mono (hSub x y)).trans hSupp
    obtain ⟨a, b, hab⟩ := hEdge x y hxy
    have hD'Edge : ∃ a b, D'.Adj a b :=
      ⟨⟨a, hDSupp (D.mem_support.mpr ⟨b, hab⟩)⟩,
        ⟨b, hDSupp (D.mem_support.mpr ⟨a, hab.symm⟩)⟩, hab⟩
    have hD'Even (v : (U : Set V)) : Even (D'.degree v) := by
      let e : D'.neighborSet v ≃ D.neighborSet v.val :=
        { toFun := fun z ↦ ⟨z.val.val, z.property⟩
          invFun := fun z ↦ ⟨⟨z.val, hDSupp (D.neighborSet_subset_support _ z.property)⟩, z.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_congr e]
      exact hEven x y v.val
    have hDT : D' ≤ T := by
      intro a b hab
      by_contra hn
      have hG : s(a.val, b.val) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr (hSub x y hab)
      let e : extra := ⟨s(a.val, b.val), Finset.mem_sdiff.mpr ⟨hG, fun ht ↦ hn (hTreeMem.mp ht)⟩⟩
      have h := congrFun he e
      have hd := hDiff x y e.val hab
      simp only [encode] at h
      by_cases hx : e.val ∈ (boundary x).edgeSet <;> by_cases hy : e.val ∈ (boundary y).edgeSet <;>
        simp_all
    obtain ⟨v, p, hp⟩ := exists_cycle_of_even_degrees D' hD'Edge hD'Even
    exact (hTree.isAcyclic.anti hDT) p hp
  have hCard := Fintype.card_le_of_injective encode hEncode
  simp only [Fintype.card_fun, Fintype.card_bool] at hCard
  have hExp : Fintype.card J ≤ extra.card :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hCard)
  have hTreeCard : treeEdges.card + 1 = U.card := by
    simp only [treeEdges, Finset.card_map]
    exact hTree.card_edgeFinset.trans (Fintype.card_coe U)
  have hExtra : extra.card + treeEdges.card = G.edgeFinset.card := Finset.card_sdiff_add_card_eq_card hTreeSub
  omega

end PEPSProofs.ReadoutBorn
