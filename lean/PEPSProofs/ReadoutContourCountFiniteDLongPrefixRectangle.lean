import PEPSProofs.ReadoutContourCountFiniteDLongPrefixSpan

/-! Place the canonical polygon in a tight rectangle for a finite strip
count. Its left boundary is fixed by the canonical origin. -/

namespace PEPSProofs.ReadoutBorn

private theorem polygonCornerAt_mem {k : ℕ} (w : Fin k → Fin 3) (i : Fin (k + 2)) :
    polygonCornerAt w i ∈ polygonCorners w := List.getElem_mem _

private theorem polygonCorner_fst_nonneg {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w)
    {p : ℤ × ℤ} (hp : p ∈ polygonCorners w) : 0 ≤ p.1 := by
  rcases Prod.Lex.toLex_le_toLex.mp (polygonCorners_min hw hp) with h | h
  · exact h.le
  · exact h.1.le

/-- Every canonical polygon has a tight bounding box with positive side
lengths, whose sum is at most half the perimeter. -/
theorem polygon_tight_rectangle {n : ℕ} {w : Fin (2 * n + 2) → Fin 3} (hw : isPolygon w) :
    ∃ (width height : ℕ) (bottom : ℤ),
      0 < width ∧ 0 < height ∧ width + height ≤ n + 2 ∧
      (∀ p ∈ polygonCorners w, 0 ≤ p.1 ∧ p.1 ≤ width ∧ bottom ≤ p.2 ∧ p.2 ≤ bottom + height) ∧
      (∃ p ∈ polygonCorners w, p.1 = (width : ℤ)) ∧
      (∃ p ∈ polygonCorners w, p.2 = bottom) ∧
      (∃ p ∈ polygonCorners w, p.2 = bottom + height) := by
  let corners := (polygonCorners w).toFinset
  have hOrigin : (0 : ℤ × ℤ) ∈ polygonCorners w := by
    simpa only [polygonCornerAt_zero] using polygonCornerAt_mem w 0
  have hEast : ((1, 0) : ℤ × ℤ) ∈ polygonCorners w := by
    simpa only [polygonCornerAt_one] using polygonCornerAt_mem w 1
  have hNorth : ((0, 1) : ℤ × ℤ) ∈ polygonCorners w := by
    simpa only [polygonCornerAt_neg_one hw] using polygonCornerAt_mem w (-1)
  have hNe : corners.Nonempty := ⟨0, List.mem_toFinset.mpr hOrigin⟩
  obtain ⟨right, hr, hRight⟩ := Finset.exists_max_image corners Prod.fst hNe
  obtain ⟨lo, hlo, hLo⟩ := Finset.exists_min_image corners Prod.snd hNe
  obtain ⟨hi, hhi, hHi⟩ := Finset.exists_max_image corners Prod.snd hNe
  have hWidth : 1 ≤ right.1 := hRight (1, 0) (List.mem_toFinset.mpr hEast)
  have hLo₀ : lo.2 ≤ 0 := hLo 0 (List.mem_toFinset.mpr hOrigin)
  have hHi₁ : 1 ≤ hi.2 := hHi (0, 1) (List.mem_toFinset.mpr hNorth)
  let width := right.1.toNat
  let height := (hi.2 - lo.2).toNat
  have hWidthCast : (width : ℤ) = right.1 := Int.toNat_of_nonneg (by omega)
  have hHeightCast : (height : ℤ) = hi.2 - lo.2 := Int.toNat_of_nonneg (by omega)
  have hTop : lo.2 + (height : ℤ) = hi.2 := by omega
  have hSpan := polygon_rectangle_spans_le hw hOrigin (List.mem_toFinset.mp hr)
    (List.mem_toFinset.mp hlo) (List.mem_toFinset.mp hhi)
  change right.1 - 0 + (hi.2 - lo.2) ≤ (n : ℤ) + 2 at hSpan
  refine ⟨width, height, lo.2, by omega, by omega, by omega, ?_,
    ⟨right, List.mem_toFinset.mp hr, hWidthCast.symm⟩, ⟨lo, List.mem_toFinset.mp hlo, rfl⟩,
    ⟨hi, List.mem_toFinset.mp hhi, hTop.symm⟩⟩
  intro p hp
  rw [hWidthCast, hTop]
  have hMem : p ∈ corners := List.mem_toFinset.mpr hp
  exact ⟨polygonCorner_fst_nonneg hw hp, hRight p hMem, hLo p hMem, hHi p hMem⟩

/-- Through perimeter 104, the short side of the bounding box has
at most 26 lattice edges. -/
theorem polygon_tight_rectangle_short_side_le_26 {n : ℕ} {w : Fin (2 * n + 2) → Fin 3}
    (hw : isPolygon w) (hn : n < 51) :
    ∃ (width height : ℕ) (bottom : ℤ),
      min width height ≤ 26 ∧
      ∀ p ∈ polygonCorners w, 0 ≤ p.1 ∧ p.1 ≤ width ∧ bottom ≤ p.2 ∧ p.2 ≤ bottom + height := by
  obtain ⟨width, height, bottom, _, _, hSpan, hInside, _, _, _⟩ := polygon_tight_rectangle hw
  have hMin : min width height ≤ 26 := by omega
  exact ⟨width, height, bottom, hMin, hInside⟩

end PEPSProofs.ReadoutBorn
