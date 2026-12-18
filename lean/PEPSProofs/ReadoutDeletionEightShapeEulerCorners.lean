import PEPSProofs.ReadoutDeletionEightShapeEulerSkeleton

/-! Corner incidence for the planar occupied-square skeleton. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph squareLatticeGraph_adj_right squareLatticeGraph_adj_up)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

/-- Label a square's four corners by its two unit offsets. -/
def readoutEightCellCorner (a : SquareLatticeVertex w h) (i : Fin 2 × Fin 2) : DualCorner w h :=
  dualCornerAt (a.1.val + i.1.val) (a.2.val + i.2.val)
    (by have := a.1.isLt; have := i.1.isLt; omega)
    (by have := a.2.isLt; have := i.2.isLt; omega)

/-- Finite corner vertices of the occupied squares. -/
def readoutEightBoxCornerVertices (S : Finset (SquareLatticeVertex w h)) : Finset (DualCorner w h) :=
  S.biUnion fun a ↦ Finset.univ.image (readoutEightCellCorner a)

theorem readoutEight_cellCorner_mem {S : Finset (SquareLatticeVertex w h)}
    {a : SquareLatticeVertex w h} (ha : a ∈ S) (i : Fin 2 × Fin 2) :
    readoutEightCellCorner a i ∈ readoutEightBoxCornerVertices S :=
  Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

private theorem dualEdge_has_common_corners {a b : SquareLatticeVertex w h}
    (e : (squareLatticeGraph w h).Adj a b) {u : DualCorner w h} (hu : u ∈ primalDualEdge a b) :
    (∃ i, u = readoutEightCellCorner a i) ∧ ∃ i, u = readoutEightCellCorner b i := by
  apply squareAdj_cases (P := fun a b ↦ ∀ u ∈ primalDualEdge a b,
    (∃ i, u = readoutEightCellCorner a i) ∧ ∃ i, u = readoutEightCellCorner b i) ?_ ?_ ?_ e u hu
  · intro a b hab u hu
    exact ((hab u ((primalDualEdge_swap b a) ▸ hu))).symm
  · intro x y hx u hu
    rw [primalDualEdge_right, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨⟨(1, 0), rfl⟩, ⟨(0, 0), rfl⟩⟩
    · exact ⟨⟨(1, 1), rfl⟩, ⟨(0, 1), rfl⟩⟩
  · intro x y hy u hu
    rw [primalDualEdge_up, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨⟨(0, 1), rfl⟩, ⟨(0, 0), rfl⟩⟩
    · exact ⟨⟨(1, 1), rfl⟩, ⟨(1, 0), rfl⟩⟩

theorem readoutEight_adjacent_cells_share_corner {a b : SquareLatticeVertex w h}
    (e : (squareLatticeGraph w h).Adj a b) :
    ∃ i j, readoutEightCellCorner a i = readoutEightCellCorner b j := by
  obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective (primalDualEdge a b)
  change s(u, v) = primalDualEdge a b at he
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := dualEdge_has_common_corners e (he ▸ Sym2.mem_mk_left u v)
  exact ⟨i, j, hi.symm.trans hj⟩

theorem readoutEight_boxSkeleton_support_subset (S : Finset (SquareLatticeVertex w h)) :
    (readoutEightBoxSkeleton S).support ⊆ (readoutEightBoxCornerVertices S : Set (DualCorner w h)) := by
  intro u hu
  obtain ⟨v, a, ha, b, e, he⟩ := ((readoutEightBoxSkeleton S).mem_support).mp hu
  obtain ⟨i, rfl⟩ := (dualEdge_has_common_corners e (he.symm ▸ Sym2.mem_mk_left u v)).1
  exact readoutEight_cellCorner_mem ha i

private theorem readoutEight_cellCorner_edges (S : Finset (SquareLatticeVertex w h))
    (hPad : HasCellPadding S) {a : SquareLatticeVertex w h} (ha : a ∈ S) :
    (readoutEightBoxSkeleton S).Adj (readoutEightCellCorner a (0, 0)) (readoutEightCellCorner a (1, 0)) ∧
    (readoutEightBoxSkeleton S).Adj (readoutEightCellCorner a (0, 0)) (readoutEightCellCorner a (0, 1)) ∧
    (readoutEightBoxSkeleton S).Adj (readoutEightCellCorner a (0, 1)) (readoutEightCellCorner a (1, 1)) := by
  obtain ⟨hx, _hx', hy, hy'⟩ := hPad a ha
  let left : Fin w := ⟨a.1.val - 1, by have := a.1.isLt; omega⟩
  let below : Fin h := ⟨a.2.val - 1, by have := a.2.isLt; omega⟩
  have hLeft : left.val + 1 = a.1.val := by dsimp [left]; omega
  have hBelow : below.val + 1 = a.2.val := by dsimp [below]; omega
  have hLeftLt : left.val + 1 < w := hLeft ▸ a.1.isLt
  have hBelowLt : below.val + 1 < h := hBelow ▸ a.2.isLt
  have hLeftAdj : (squareLatticeGraph w h).Adj (left, a.2) a := by
    convert squareLatticeGraph_adj_right left a.2 hLeftLt using 1
    exact Prod.ext (Fin.ext hLeft.symm) rfl
  have hBelowAdj : (squareLatticeGraph w h).Adj (a.1, below) a := by
    convert squareLatticeGraph_adj_up a.1 below hBelowLt using 1
    exact Prod.ext rfl (Fin.ext hBelow.symm)
  refine ⟨⟨a, ha, (a.1, below), hBelowAdj.symm, ?_⟩,
    ⟨a, ha, (left, a.2), hLeftAdj.symm, ?_⟩,
    ⟨a, ha, (a.1, ⟨a.2.val + 1, hy'⟩), squareLatticeGraph_adj_up a.1 a.2 hy', ?_⟩⟩
  · rw [primalDualEdge_swap a (a.1, below),
      show a = (a.1, ⟨below.val + 1, hBelowLt⟩) from Prod.ext rfl (Fin.ext hBelow.symm),
      primalDualEdge_up]
    simp [readoutEightCellCorner, dualCornerAt]
  · rw [primalDualEdge_swap a (left, a.2),
      show a = (⟨left.val + 1, hLeftLt⟩, a.2) from Prod.ext (Fin.ext hLeft.symm) rfl,
      primalDualEdge_right]
    simp [readoutEightCellCorner, dualCornerAt]
  · rw [primalDualEdge_up]
    rfl

/-- Adjacent cells glue their corner paths, so an edge-connected support has
a connected occupied corner graph. -/
theorem readoutEight_boxSkeleton_connected (S : Finset (SquareLatticeVertex w h))
    (hPad : HasCellPadding S) (hConn : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected) :
    ((readoutEightBoxSkeleton S).induce (readoutEightBoxCornerVertices S : Set (DualCorner w h))).Connected := by
  let G := (readoutEightBoxSkeleton S).induce (readoutEightBoxCornerVertices S : Set (DualCorner w h))
  let cell (a : (S : Set (SquareLatticeVertex w h))) (i : Fin 2 × Fin 2) :
      (readoutEightBoxCornerVertices S : Set (DualCorner w h)) :=
    ⟨readoutEightCellCorner a.val i, readoutEight_cellCorner_mem a.property i⟩
  have hLocal (a : (S : Set (SquareLatticeVertex w h))) (i : Fin 2 × Fin 2) :
      G.Reachable (cell a (0,0)) (cell a i) := by
    obtain ⟨hB, hL, hT⟩ := readoutEight_cellCorner_edges S hPad a.property
    have hb : G.Adj (cell a (0, 0)) (cell a (1, 0)) := hB
    have hl : G.Adj (cell a (0, 0)) (cell a (0, 1)) := hL
    have ht : G.Adj (cell a (0, 1)) (cell a (1, 1)) := hT
    obtain ⟨i, j⟩ := i
    fin_cases i <;> fin_cases j
    · exact Reachable.rfl
    · exact hl.reachable
    · exact hb.reachable
    · exact hl.reachable.trans ht.reachable
  have hOrigins (a b : (S : Set (SquareLatticeVertex w h))) :
      G.Reachable (cell a (0, 0)) (cell b (0, 0)) := by
    obtain ⟨p⟩ := hConn.preconnected a b
    induction p with
    | nil => exact Reachable.rfl
    | @cons x y z hAdj _ ih =>
      obtain ⟨i, j, he⟩ := readoutEight_adjacent_cells_share_corner hAdj
      have hs : cell x i = cell y j := Subtype.ext he
      exact (hLocal x i).trans <| hs.symm ▸ (hLocal y j).symm.trans ih
  have hCover (v : (readoutEightBoxCornerVertices S : Set (DualCorner w h))) :
      ∃ a i, v = cell a i := by
    obtain ⟨a, ha, he⟩ := Finset.mem_biUnion.mp v.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    exact ⟨⟨a, ha⟩, i, Subtype.ext hi.symm⟩
  obtain ⟨a⟩ := hConn.nonempty
  let _ : Nonempty (readoutEightBoxCornerVertices S : Set (DualCorner w h)) := ⟨cell a (0, 0)⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨a, i, rfl⟩ := hCover x
  obtain ⟨b, j, rfl⟩ := hCover y
  exact (hLocal a i).symm.trans ((hOrigins a b).trans (hLocal b j))

end PEPSProofs.ReadoutBorn
