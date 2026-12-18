import PEPSProofs.ReadoutContourCountPerimeterBridge
import PEPSProofs.ReadoutContourCountTorusPerimeter

/-! The edges of the occupied planar squares are the duals of the primal
edges incident to an occupied cell. Padding keeps those primal edges inside
the finite box. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj_right squareLatticeGraph_adj_up)
open SimpleGraph
open scoped BigOperators

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

private theorem primalDualEdge_not_isDiag {a b : SquareLatticeVertex w h}
    (e : (squareLatticeGraph w h).Adj a b) : ¬ (primalDualEdge a b).IsDiag := by
  apply squareAdj_cases (P := fun a b ↦ ¬ (primalDualEdge a b).IsDiag) ?_ ?_ ?_ e
  · intro a b he
    rwa [primalDualEdge_swap]
  · intro x y hx
    rw [primalDualEdge_right, Sym2.mk_isDiag_iff]
    intro he
    have hs := congrArg (fun a : DualCorner w h ↦ a.2.val) he
    change y.val = y.val + 1 at hs
    omega
  · intro x y hy
    rw [primalDualEdge_up, Sym2.mk_isDiag_iff]
    intro he
    have hs := congrArg (fun a : DualCorner w h ↦ a.1.val) he
    change x.val = x.val + 1 at hs
    omega

/-- A corner edge is present whenever it bounds an occupied cell. -/
def readoutEightBoxSkeleton (S : Finset (SquareLatticeVertex w h)) : SimpleGraph (DualCorner w h) where
  Adj u v := ∃ a ∈ S, ∃ b, (squareLatticeGraph w h).Adj a b ∧ primalDualEdge a b = s(u, v)
  symm := ⟨fun _ _ ⟨a, ha, b, hb, he⟩ ↦ ⟨a, ha, b, hb, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, hb, he⟩ ↦ primalDualEdge_not_isDiag hb (he ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

noncomputable instance (S : Finset (SquareLatticeVertex w h)) : DecidableRel (readoutEightBoxSkeleton S).Adj :=
  Classical.decRel _

private def crossedCellEdge : Sym2 (SquareLatticeVertex w h) → Sym2 (DualCorner w h) :=
  Sym2.lift ⟨primalDualEdge, primalDualEdge_swap⟩

/-- Counting the distinct square sides costs at most one for an outward
incidence and one for an internal primal edge. -/
theorem readoutEight_boxSkeleton_twice_card_le (S : Finset (SquareLatticeVertex w h))
    (hPad : HasCellPadding S) :
    2 * (readoutEightBoxSkeleton S).edgeFinset.card ≤
      4 * S.card + supportBoundaryCount (squareLatticeGraph w h) S := by
  classical
  let G := squareLatticeGraph w h
  let internal := (G.induce (S : Set (SquareLatticeVertex w h))).edgeFinset
  let f (e : Sym2 (S : Set (SquareLatticeVertex w h))) := crossedCellEdge (e.map Subtype.val)
  let outward := outwardCellPairs S
  let k (p : SquareLatticeVertex w h × SquareLatticeVertex w h) := primalDualEdge p.1 p.2
  have hSub : (readoutEightBoxSkeleton S).edgeFinset ⊆ internal.image f ∪ outward.image k := by
    intro e he
    obtain ⟨u, v⟩ := e
    obtain ⟨a, ha, b, hb, he⟩ := SimpleGraph.mem_edgeFinset.mp he
    by_cases hs : b ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨s(⟨a, ha⟩, ⟨b, hs⟩), SimpleGraph.mem_edgeFinset.mpr hb, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b), mem_outwardCellPairs.mpr ⟨ha,hs,hb⟩, he⟩)
  have hCard : (readoutEightBoxSkeleton S).edgeFinset.card ≤ internal.card + outward.card := by
    calc
      _ ≤ (internal.image f ∪ outward.image k).card := Finset.card_le_card hSub
      _ ≤ (internal.image f).card + (outward.image k).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hDegree : (∑ a ∈ S, G.degree a) ≤ 4 * S.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := S) (fun _ ha ↦ squareDegree_le_of_padding S hPad ha)
  have hSum : outward.card + 2 * internal.card = ∑ a ∈ S, G.degree a := by
    rw [card_outwardCellPairs]
    exact supportBoundaryCount_add_twice_internal G S
  rw [← card_outwardCellPairs]
  change 2 * (readoutEightBoxSkeleton S).edgeFinset.card ≤ 4 * S.card + outward.card
  omega

end PEPSProofs.ReadoutBorn
