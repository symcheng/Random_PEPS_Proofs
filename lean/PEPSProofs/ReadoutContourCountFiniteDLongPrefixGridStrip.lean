import PEPSProofs.ReadoutContourCountFiniteDLongPrefixBoxInjection
import PEPSProofs.ReadoutContourCountCycleCode
import TNLean.PEPS.SquareLatticeCoordinateSwap

/-! Place the exact contour in QICLean's square-lattice graph. TNLean's
coordinate-swap isomorphism puts the shorter side across the strip. -/

namespace PEPSProofs.ReadoutBorn

open ManyBody (squareLatticeGraph squareLatticeGraph_adj
  squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor)

private theorem adj_of_gridPoint_step {w h : ℕ} {u v : DualCorner w h} {d : Fin 4}
    (he : gridPoint v = gridPoint u + step d) : (squareLatticeGraph (w + 1) (h + 1)).Adj u v := by
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  rw [squareLatticeGraph_adj]
  fin_cases d <;>
    simp [gridPoint, step, Prod.add_def] at hx hy
  · exact Or.inl ⟨Fin.ext (by omega), Or.inl (by omega)⟩
  · exact Or.inr ⟨Fin.ext (by omega), Or.inl (by omega)⟩
  · exact Or.inl ⟨Fin.ext (by omega), Or.inr (by omega)⟩
  · exact Or.inr ⟨Fin.ext (by omega), Or.inr (by omega)⟩

private def finiteBoxPoint {w h : ℕ} (p : ℤ × ℤ)
    (hx : 0 ≤ p.1 ∧ p.1 ≤ w) (hy : 0 ≤ p.2 ∧ p.2 ≤ h) : DualCorner w h :=
  (⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩)

private theorem gridPoint_finiteBoxPoint {w h : ℕ} (p : ℤ × ℤ)
    (hx : 0 ≤ p.1 ∧ p.1 ≤ w) (hy : 0 ≤ p.2 ∧ p.2 ≤ h) :
    gridPoint (finiteBoxPoint p hx hy) = p := by
  apply Prod.ext
  · exact Int.toNat_of_nonneg hx.1
  · exact Int.toNat_of_nonneg hy.1

/-- The original lattice vertices give an injective cyclic sequence in
its finite rectangle, using precisely one edge at every step. -/
theorem polygon_in_finite_box {k w h : ℕ} {word : Fin k → Fin 3} (hw : isPolygon word) (bottom : ℤ)
    (hBox : ∀ p ∈ polygonCorners word,
      0 ≤ p.1 ∧ p.1 ≤ w ∧ bottom ≤ p.2 ∧ p.2 ≤ bottom + h) :
    ∃ f : Fin (k + 2) → DualCorner w h,
      Function.Injective f ∧
      (∀ i, gridPoint (f i) = polygonBoxCorner word bottom i) ∧
      ∀ i, (squareLatticeGraph (w + 1) (h + 1)).Adj (f i) (f (i + 1)) := by
  have hBounds (i : Fin (k + 2)) :
      (0 ≤ (polygonBoxCorner word bottom i).1 ∧ (polygonBoxCorner word bottom i).1 ≤ w) ∧
      (0 ≤ (polygonBoxCorner word bottom i).2 ∧ (polygonBoxCorner word bottom i).2 ≤ h) := by
    obtain ⟨h₀, hW, hB, hH⟩ := hBox (polygonCornerAt word i) (List.getElem_mem _)
    simp only [polygonBoxCorner, Prod.sub_def, sub_zero]
    omega
  let corner (i : Fin (k + 2)) : DualCorner w h :=
    finiteBoxPoint (polygonBoxCorner word bottom i) (hBounds i).1 (hBounds i).2
  have hGrid (i : Fin (k + 2)) : gridPoint (corner i) = polygonBoxCorner word bottom i :=
    gridPoint_finiteBoxPoint _ _ _
  refine ⟨corner, ?_, hGrid, ?_⟩
  · intro i j he
    have hPoint := congrArg gridPoint he
    rw [hGrid, hGrid] at hPoint
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (polygonCorners_nodup hw)).mp (sub_left_injective hPoint)
  · intro i
    obtain ⟨d, hd⟩ := polygonCornerAt_unit_step hw i
    apply adj_of_gridPoint_step (d := d)
    rw [hGrid, hGrid, polygonBoxCorner, polygonBoxCorner, hd]
    abel

/-- Through perimeter 104 the canonical contours fit strips at most
27 vertices wide, after swapping coordinates when needed. -/
theorem polygon_in_finite_strip {n : ℕ} {word : Fin (2 * n + 2) → Fin 3}
    (hw : isPolygon word) (hn : n < 51) :
    ∃ (width height : ℕ) (f : Fin (2 * n + 2 + 2) → DualCorner width height),
      width ≤ 26 ∧ width + height ≤ n + 2 ∧ Function.Injective f ∧
      (∀ i, (squareLatticeGraph (width + 1) (height + 1)).Adj (f i) (f (i + 1))) ∧
      (cyclicEdges f).card = 2 * n + 4 := by
  obtain ⟨w, h, bottom, _, _, hSpan, hBox, _, _, _⟩ := polygon_tight_rectangle hw
  obtain ⟨f, hf, _, hAdj⟩ := polygon_in_finite_box hw bottom hBox
  by_cases hWH : w ≤ h
  · exact ⟨w, h, f, by omega, hSpan, hf, hAdj, card_cyclicEdges (by omega) hf⟩
  · let swap := TNLean.PEPS.squareLatticeCoordinateSwap (width := w + 1) (height := h + 1)
    have hInj : Function.Injective (swap ∘ f) := swap.injective.comp hf
    refine ⟨h, w, swap ∘ f, by omega, by omega, hInj, ?_, card_cyclicEdges (by omega) hInj⟩
    intro i
    exact (swap.map_rel_iff).2 (hAdj i)

end PEPSProofs.ReadoutBorn
