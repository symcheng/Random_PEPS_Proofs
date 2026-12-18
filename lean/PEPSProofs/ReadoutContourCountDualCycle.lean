import PEPSProofs.ReadoutContourCountDualCrossing

/-! For the outer boundary or a single hole with connected phases, an
extracted cycle contains exactly the actual finite dual boundary edges. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor squareLatticeGraph_adj_right
  squareLatticeGraph_adj_up)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

private theorem dualGraph_le_of_masks {G T : SimpleGraph (DualCorner w h)}
    [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hGrid : G ≤ squareLatticeGraph (w + 1) (h + 1))
    (hX : ∀ x y, dualHorizontal G x y ≠ 0 → dualHorizontal T x y ≠ 0)
    (hY : ∀ x y, dualVertical G x y ≠ 0 → dualVertical T x y ≠ 0) : G ≤ T := by
  have east {a b : Fin (w + 1)} (y : Fin (h + 1)) (e : a.val + 1 = b.val) (he : G.Adj (a, y) (b, y)) :
      T.Adj (a, y) (b, y) := by
    have ha : a.val < w := by have := b.isLt; omega
    have hy : y.val ≤ h := Nat.le_of_lt_succ y.isLt
    have hTarget : dualCornerAt (w := w) (h := h) (a.val + 1) y.val (by omega) hy = (b, y) :=
      Prod.ext (Fin.ext e) rfl
    have hLeft := dualHorizontal_ne_zero_iff G ha hy
    have hRight := dualHorizontal_ne_zero_iff T ha hy
    rw [hTarget] at hLeft hRight
    exact hRight.mp (hX _ _ (hLeft.mpr he))
  have north {a b : Fin (h + 1)} (x : Fin (w + 1)) (e : a.val + 1 = b.val) (he : G.Adj (x, a) (x, b)) :
      T.Adj (x, a) (x, b) := by
    have ha : a.val < h := by have := b.isLt; omega
    have hx : x.val ≤ w := Nat.le_of_lt_succ x.isLt
    have hTarget : dualCornerAt (w := w) (h := h) x.val (a.val + 1) hx (by omega) = (x, b) :=
      Prod.ext rfl (Fin.ext e)
    have hLeft := dualVertical_ne_zero_iff G hx ha
    have hRight := dualVertical_ne_zero_iff T hx ha
    rw [hTarget] at hLeft hRight
    exact hRight.mp (hY _ _ (hLeft.mpr he))
  rintro ⟨ax, ay⟩ ⟨bx, by'⟩ he
  have hg := hGrid he
  rw [squareLatticeGraph_adj] at hg
  rcases hg with ⟨rfl, hx | hx⟩ | ⟨rfl, hy | hy⟩
  · exact east _ hx he
  · exact (east _ hx he.symm).symm
  · exact north _ hy he
  · exact (north _ hy he.symm).symm

private theorem existence_of_nonzero_mask (G : SimpleGraph (DualCorner w h)) [DecidableRel G.Adj]
    (hGrid : G ≤ squareLatticeGraph (w + 1) (h + 1)) (hne : ∃ a b, G.Adj a b) :
    (∃ x y, dualHorizontal G x y ≠ 0) ∨ ∃ x y, dualVertical G x y ≠ 0 := by
  classical
  by_contra! h
  have hG : G ≤ ⊥ := dualGraph_le_of_masks hGrid
    (fun x y hn ↦ (hn (h.1 x y)).elim)
    (fun x y hn ↦ (hn (h.2 x y)).elim)
  obtain ⟨a, b, e⟩ := hne
  exact hG e

private theorem crosses_mono_masks {C D : EvenGridContour}
    (hX : ∀ x y, C.horizontal x y ≠ 0 → D.horizontal x y ≠ 0)
    (hY : ∀ x y, C.vertical x y ≠ 0 → D.vertical x y ≠ 0)
    {a b : SquareLatticeVertex w h} (hs : C.crosses a b) : D.crosses a b := by
  rcases hs with ⟨h, ⟨e, he⟩ | ⟨e, he⟩⟩ | ⟨h, ⟨e, he⟩ | ⟨e, he⟩⟩
  · exact Or.inl ⟨h, Or.inl ⟨e, hY _ _ he⟩⟩
  · exact Or.inl ⟨h, Or.inr ⟨e, hY _ _ he⟩⟩
  · exact Or.inr ⟨h, Or.inl ⟨e, hX _ _ he⟩⟩
  · exact Or.inr ⟨h, Or.inr ⟨e, hX _ _ he⟩⟩

/-- Every even boundary subgraph with an edge is already the entire dual
boundary if both the padded region and its complement are connected. -/
theorem evenSubgraph_eq_boxCellBoundary
    (S : Finset (SquareLatticeVertex w h)) (hp : HasCellPadding S)
    (hS : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected)
    (hSc : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).Connected)
    (T : SimpleGraph (DualCorner w h)) [DecidableRel T.Adj]
    (hT : T ≤ contourDualGraph w h (boxCellContour S))
    (hEven : ∀ v, Even (T.degree v)) (hne : ∃ a b, T.Adj a b) :
    T = contourDualGraph w h (boxCellContour S) := by
  let G := contourDualGraph w h (boxCellContour S)
  have hGrid := hT.trans (contourDualGraph_le (boxCellContour S))
  let C := dualContour T hGrid hEven
  have hX x y : C.horizontal x y ≠ 0 → (boxCellContour S).horizontal x y ≠ 0 := by
    intro h
    rw [← dualHorizontal_boxCellContour]
    exact dualHorizontal_nonzero_mono hT h
  have hY x y : C.vertical x y ≠ 0 → (boxCellContour S).vertical x y ≠ 0 := by
    intro h
    rw [← dualVertical_boxCellContour]
    exact dualVertical_nonzero_mono hT h
  have hCrossX {x y : ℕ} (hn : (boxCellContour S).horizontal x y ≠ 0) :
      ∃ a b : SquareLatticeVertex w h, (squareLatticeGraph w h).Adj a b ∧
        ∀ D : EvenGridContour, D.crosses a b ↔ D.horizontal x y ≠ 0 := by
    obtain ⟨hx, hy, hy'⟩ := boxCellContour_horizontal_interior S hp hn
    let a : SquareLatticeVertex w h := (⟨x, hx⟩, ⟨y - 1, by omega⟩)
    let b : SquareLatticeVertex w h := (⟨x, hx⟩, ⟨y, hy'⟩)
    have hStep : y - 1 + 1 = y := by omega
    have hNext : y - 1 + 1 < h := by omega
    have heq : ((⟨x, hx⟩, ⟨y - 1 + 1, hNext⟩) : SquareLatticeVertex w h) = b :=
      Prod.ext rfl (Fin.ext hStep)
    refine ⟨a, b, ?_, fun D ↦ ?_⟩
    · rw [← heq]
      exact squareLatticeGraph_adj_up ⟨x, hx⟩ ⟨y - 1, by omega⟩ hNext
    · rw [← heq, crosses_up_iff D hx hNext, hStep]
  have hCrossY {x y : ℕ} (hn : (boxCellContour S).vertical x y ≠ 0) :
      ∃ a b : SquareLatticeVertex w h, (squareLatticeGraph w h).Adj a b ∧
        ∀ D : EvenGridContour, D.crosses a b ↔ D.vertical x y ≠ 0 := by
    obtain ⟨hx, hx', hy⟩ := boxCellContour_vertical_interior S hp hn
    let a : SquareLatticeVertex w h := (⟨x - 1, by omega⟩, ⟨y, hy⟩)
    let b : SquareLatticeVertex w h := (⟨x, hx'⟩, ⟨y, hy⟩)
    have hStep : x - 1 + 1 = x := by omega
    have hNext : x - 1 + 1 < w := by omega
    have heq : ((⟨x - 1 + 1, hNext⟩, ⟨y, hy⟩) : SquareLatticeVertex w h) = b :=
      Prod.ext (Fin.ext hStep) rfl
    refine ⟨a, b, ?_, fun D ↦ ?_⟩
    · rw [← heq]
      exact squareLatticeGraph_adj_right ⟨x - 1, by omega⟩ ⟨y, hy⟩ hNext
    · rw [← heq, crosses_right_iff D hNext hy, hStep]
  have hNonempty : ∃ a b, (squareLatticeGraph w h).Adj a b ∧ C.crosses a b := by
    rcases existence_of_nonzero_mask T hGrid hne with ⟨x, y, hn⟩ | ⟨x, y, hn⟩
    · obtain ⟨a, b, e, he⟩ := hCrossX (hX x y hn)
      exact ⟨a, b, e, (he C).mpr hn⟩
    · obtain ⟨a, b, e, he⟩ := hCrossY (hY x y hn)
      exact ⟨a, b, e, (he C).mpr hn⟩
  have hCross := C.crosses_eq_boundary hS hSc
    (fun a b e h ↦ (boxCellContour_crosses_iff S e).mp (crosses_mono_masks hX hY h)) hNonempty
  have hRevX x y (hn : dualHorizontal G x y ≠ 0) : dualHorizontal T x y ≠ 0 := by
    rw [show dualHorizontal G x y = _ from dualHorizontal_boxCellContour S x y] at hn
    obtain ⟨a, b, e, he⟩ := hCrossX hn
    exact (he C).mp ((hCross a b e).mpr ((boxCellContour_crosses_iff S e).mp ((he _).mpr hn)))
  have hRevY x y (hn : dualVertical G x y ≠ 0) : dualVertical T x y ≠ 0 := by
    rw [show dualVertical G x y = _ from dualVertical_boxCellContour S x y] at hn
    obtain ⟨a, b, e, he⟩ := hCrossY hn
    exact (he C).mp ((hCross a b e).mpr ((boxCellContour_crosses_iff S e).mp ((he _).mpr hn)))
  exact le_antisymm hT (dualGraph_le_of_masks (contourDualGraph_le _) hRevX hRevY)

/-- A nonempty padded region with connected inside and outside has a
simple dual boundary. Applies individually to the filled exterior shape
and to a hole after supplying their two connectivity proofs. -/
theorem exists_simple_cycle_eq_boxCellBoundary
    (S : Finset (SquareLatticeVertex w h)) (hp : HasCellPadding S)
    (hS : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected)
    (hSc : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).Connected) :
    let G := contourDualGraph w h (boxCellContour S)
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ trailEdgeGraph p = G := by
  intro G
  obtain ⟨v, hv⟩ := hS.nonempty
  obtain ⟨a, p, hCycle⟩ := exists_cycle_of_even_degrees G (contourDualGraph_nonempty S ⟨v, hv⟩)
    (boxCellContour_even_degree S)
  refine ⟨a, p, hCycle, evenSubgraph_eq_boxCellBoundary S hp hS hSc (trailEdgeGraph p)
    (trailEdgeGraph_le p) (trailEdgeGraph_even_degree p hCycle.isTrail) ?_⟩
  have hn : p.edges ≠ [] := fun h ↦ hCycle.not_nil (Walk.edges_eq_nil.mp h)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hn
  obtain ⟨u, v⟩ := e
  exact ⟨u, v, (trailEdgeGraph_adj_iff p).mpr he⟩

end PEPSProofs.ReadoutBorn
