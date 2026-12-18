import PEPSProofs.ReadoutContourCountDualDegree
import PEPSProofs.ReadoutContourCountCycleParity
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Normalize a simple dual cycle before recording relative turns:
start at the lexicographically first corner, depart east, and return south. -/

open ManyBody (squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ} {G : SimpleGraph (DualCorner w h)}

private def checkerboard (a : DualCorner w h) : ZMod 2 := (a.1.val : ZMod 2) + (a.2.val : ZMod 2)

private theorem checkerboard_adj {a b : DualCorner w h} (e : (squareLatticeGraph (w + 1) (h + 1)).Adj a b) :
    checkerboard a + checkerboard b = 1 := by
  have hDouble : ∀ x : ZMod 2, x + x = 0 := by decide +kernel
  rw [squareLatticeGraph_adj] at e
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp only [squareLatticeHorizontalNeighbor, squareLatticeVerticalNeighbor] at e
  rcases e with ⟨rfl, hx | hx⟩ | ⟨rfl, hy | hy⟩
  · have hc := congrArg (fun n : ℕ ↦ (n : ZMod 2)) hx
    push_cast at hc
    unfold checkerboard
    rw [← hc]
    change ((ax.val : ZMod 2) + (ay.val : ZMod 2)) +
      (((ax.val : ZMod 2) + 1) + (ay.val : ZMod 2)) = 1
    rw [show ∀ (x y : ZMod 2), x + y + (x + 1 + y) = (x + x) + (y + y) + 1 by intros; abel]
    simp [hDouble]
  · have hc := congrArg (fun n : ℕ ↦ (n : ZMod 2)) hx
    push_cast at hc
    unfold checkerboard
    rw [← hc]
    change (((bx.val : ZMod 2) + 1) + (ay.val : ZMod 2)) +
      ((bx.val : ZMod 2) + (ay.val : ZMod 2)) = 1
    rw [show ∀ (x y : ZMod 2), x + 1 + y + (x + y) = (x + x) + (y + y) + 1 by intros; abel]
    simp [hDouble]
  · have hc := congrArg (fun n : ℕ ↦ (n : ZMod 2)) hy
    push_cast at hc
    unfold checkerboard
    rw [← hc]
    change ((ax.val : ZMod 2) + (ay.val : ZMod 2)) +
      ((ax.val : ZMod 2) + ((ay.val : ZMod 2) + 1)) = 1
    rw [show ∀ (x y : ZMod 2), x + y + (x + (y + 1)) = (x + x) + (y + y) + 1 by intros; abel]
    simp [hDouble]
  · have hc := congrArg (fun n : ℕ ↦ (n : ZMod 2)) hy
    push_cast at hc
    unfold checkerboard
    rw [← hc]
    change ((ax.val : ZMod 2) + ((by'.val : ZMod 2) + 1)) +
      ((ax.val : ZMod 2) + (by'.val : ZMod 2)) = 1
    rw [show ∀ (x y : ZMod 2), x + (y + 1) + (x + y) = (x + x) + (y + y) + 1 by intros; abel]
    simp [hDouble]

private theorem walk_parity (hG : G ≤ squareLatticeGraph (w + 1) (h + 1))
    {a b : DualCorner w h} (p : G.Walk a b) :
    (p.length : ZMod 2) = checkerboard a + checkerboard b := by
  have hDouble : ∀ x : ZMod 2, x + x = 0 := by decide +kernel
  induction p with
  | nil => simp [hDouble]
  | @cons a c b e p ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, ih, ← checkerboard_adj (hG e)]
    rw [show checkerboard c + checkerboard b + (checkerboard a + checkerboard c) =
      checkerboard a + checkerboard b + (checkerboard c + checkerboard c) by abel]
    simp [hDouble]

/-- Only the even lengths starting at four can occur in the contour series. -/
theorem grid_cycle_length (hG : G ≤ squareLatticeGraph (w + 1) (h + 1))
    {a : DualCorner w h} {p : G.Walk a a} (hc : p.IsCycle) :
    ∃ n : ℕ, p.length = 2 * n + 4 := by
  have hEven : Even p.length := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [walk_parity hG p]
    have hDouble : ∀ x : ZMod 2, x + x = 0 := by decide +kernel
    exact hDouble _
  obtain ⟨k, hk⟩ := hEven
  have hLen := hc.three_le_length
  exact ⟨k - 2, by omega⟩

def IsGridEast (a b : DualCorner w h) : Prop := a.1.val + 1 = b.1.val ∧ a.2 = b.2

def IsGridNorth (a b : DualCorner w h) : Prop := a.2.val + 1 = b.2.val ∧ a.1 = b.1

private theorem east_or_north_of_lex_min {a b : DualCorner w h}
    (hLex : toLex a ≤ toLex b) (e : (squareLatticeGraph (w + 1) (h + 1)).Adj a b) :
    IsGridEast a b ∨ IsGridNorth a b := by
  rw [squareLatticeGraph_adj] at e
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp only [squareLatticeHorizontalNeighbor, squareLatticeVerticalNeighbor] at e
  rcases e with ⟨rfl, hx | hx⟩ | ⟨rfl, hy | hy⟩
  · exact Or.inl ⟨hx, rfl⟩
  · have hlt : toLex (bx, ay) < toLex (ax, ay) :=
      Prod.Lex.left _ _ (show bx.val < ax.val by omega)
    exact (not_le_of_gt hlt hLex).elim
  · exact Or.inr ⟨hy, rfl⟩
  · have hlt : toLex (ax, by') < toLex (ax, ay) :=
      Prod.Lex.right _ (show by'.val < ay.val by omega)
    exact (not_le_of_gt hlt hLex).elim

private theorem east_unique {a b c : DualCorner w h} (hb : IsGridEast a b) (hc : IsGridEast a c) : b = c :=
  Prod.ext (Fin.ext (hb.1.symm.trans hc.1)) (hb.2.symm.trans hc.2)

private theorem north_unique {a b c : DualCorner w h} (hb : IsGridNorth a b) (hc : IsGridNorth a c) : b = c :=
  Prod.ext (hb.2.symm.trans hc.2) (Fin.ext (hb.1.symm.trans hc.1))

/-- A simple cycle has a canonical choice of start corner and orientation,
preserving its entire edge set. This gives the two fixed headings of the
elementary polygon code. -/
theorem exists_grid_cycle_east_at_first_corner (hG : G ≤ squareLatticeGraph (w + 1) (h + 1))
    {a : DualCorner w h} {p : G.Walk a a} (hp : p.IsCycle) :
    ∃ b, ∃ q : G.Walk b b, q.IsCycle ∧ trailEdgeGraph q = trailEdgeGraph p ∧
      (∀ u ∈ q.support, toLex b ≤ toLex u) ∧ IsGridEast b q.snd ∧ IsGridNorth b q.penultimate := by
  have hS : p.support.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨b, hb, hMin⟩ := Finset.exists_min_image p.support.toFinset toLex hS
  let hMem := List.mem_toFinset.mp hb
  let q := p.rotate b hMem
  have hq : q.IsCycle := hp.rotate hMem
  have hEdges : trailEdgeGraph q = trailEdgeGraph p := by
    ext x y
    rw [trailEdgeGraph_adj_iff, trailEdgeGraph_adj_iff]
    exact (p.rotate_edges b hMem).mem_iff
  have hMin' (u) (hu : u ∈ q.support) : toLex b ≤ toLex u :=
    hMin u (List.mem_toFinset.mpr ((p.mem_support_rotate_iff b hMem).mp hu))
  have hs := east_or_north_of_lex_min
    (hMin' q.snd (List.mem_of_mem_tail (q.snd_mem_tail_support hq.not_nil))) (hG (q.adj_snd hq.not_nil))
  have ht := east_or_north_of_lex_min
    (hMin' q.penultimate (List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq.not_nil)))
    (hG (q.adj_penultimate hq.not_nil).symm)
  rcases hs with hEast | hNorth
  · refine ⟨b, q, hq, hEdges, hMin', hEast, ht.resolve_left ?_⟩
    exact fun hLast ↦ hq.snd_ne_penultimate (east_unique hEast hLast)
  · have hLast := ht.resolve_right (fun hLast ↦ hq.snd_ne_penultimate (north_unique hNorth hLast))
    have hRevEdges : trailEdgeGraph q.reverse = trailEdgeGraph q := by
      ext x y
      rw [trailEdgeGraph_adj_iff, trailEdgeGraph_adj_iff]
      simp
    refine ⟨b, q.reverse, Walk.isCycle_reverse.mpr hq, hRevEdges.trans hEdges, ?_, ?_, ?_⟩
    · intro u hu
      exact hMin' u (by simpa using hu)
    · simpa only [Walk.snd_reverse] using hLast
    · simpa only [Walk.penultimate_reverse] using hNorth

end PEPSProofs.ReadoutBorn
