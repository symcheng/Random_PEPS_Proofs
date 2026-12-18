import PEPSProofs.ReadoutContourCountFiniteDLongPrefixCycleEdges
import PEPSProofs.ReadoutContourCountFiniteDLongPrefixRectangle

/-! Shifting a tight bounding box to height zero preserves the polygon's
edge code without needing to record the original vertical offset. -/

namespace PEPSProofs.ReadoutBorn

private theorem vertex_in_cyclicEdges {α : Type*} [DecidableEq α] {m : ℕ} [NeZero m]
    {f : Fin m → α} {p : α} :
    (∃ e ∈ cyclicEdges f, p ∈ e) ↔ ∃ i, f i = p := by
  constructor
  · rintro ⟨e, he, hp⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    rcases Sym2.mem_iff.mp hp with h | h
    · exact ⟨i, h.symm⟩
    · exact ⟨i + 1, h.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨s(f i, f (i + 1)), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      Sym2.mem_mk_left _ _⟩

/-- Shift the bottom coordinate of a containing box to zero. -/
def polygonBoxCorner {k : ℕ} (w : Fin k → Fin 3) (bottom : ℤ) (i : Fin (k + 2)) : ℤ × ℤ :=
  polygonCornerAt w i - (0, bottom)

private theorem polygonBoxCorner_min {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w)
    (bottom : ℤ) (i : Fin (k + 2)) : toLex (polygonBoxCorner w bottom 0) ≤ toLex (polygonBoxCorner w bottom i) := by
  have hMem : polygonCornerAt w i ∈ polygonCorners w := List.getElem_mem _
  have hMin := polygonCorners_min hw hMem
  rw [Prod.Lex.toLex_le_toLex] at hMin ⊢
  simp only [polygonBoxCorner, polygonCornerAt_zero, Prod.sub_def, sub_zero, Prod.fst_zero,
    Prod.snd_zero]
  rcases hMin with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, sub_le_sub_right h.2 bottom⟩

private theorem polygonBoxCorner_injective {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w)
    (bottom : ℤ) : Function.Injective (polygonBoxCorner w bottom) := by
  intro i j he
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (polygonCorners_nodup hw)).mp (sub_left_injective he)

/-- A normalized box edge set determines its canonical polygon and the
vertical shift of the box. Matching edge sets have the same least
vertex, so their first east edges agree. -/
theorem polygonBoxCorner_edges_injective {k : ℕ} {u v : Fin k → Fin 3} (hu : isPolygon u)
    (hv : isPolygon v) {b₁ b₂ : ℤ}
    (hEdges : cyclicEdges (polygonBoxCorner u b₁) = cyclicEdges (polygonBoxCorner v b₂)) : u = v ∧ b₁ = b₂ := by
  have hU : ∃ i, polygonBoxCorner u b₁ i = polygonBoxCorner v b₂ 0 := by
    rw [← vertex_in_cyclicEdges, hEdges, vertex_in_cyclicEdges]
    exact ⟨0, rfl⟩
  have hV : ∃ j, polygonBoxCorner v b₂ j = polygonBoxCorner u b₁ 0 := by
    rw [← vertex_in_cyclicEdges, ← hEdges, vertex_in_cyclicEdges]
    exact ⟨0, rfl⟩
  obtain ⟨i, hi⟩ := hU
  obtain ⟨j, hj⟩ := hV
  have hMinU := polygonBoxCorner_min hu b₁ i
  have hMinV := polygonBoxCorner_min hv b₂ j
  rw [hi] at hMinU
  rw [hj] at hMinV
  have hRoot : polygonBoxCorner u b₁ 0 = polygonBoxCorner v b₂ 0 :=
    congrArg ofLex (le_antisymm hMinU hMinV)
  have hBottom : b₁ = b₂ := by
    have he := congrArg Prod.snd hRoot
    rw [polygonBoxCorner, polygonBoxCorner, polygonCornerAt_zero, polygonCornerAt_zero] at he
    change (0 : ℤ) - b₁ = 0 - b₂ at he
    exact sub_right_injective he
  subst b₂
  have hEast : polygonBoxCorner u b₁ 1 = polygonBoxCorner v b₁ 1 := by
    simp only [polygonBoxCorner, polygonCornerAt_one]
  have hVertices := cyclicVertices_eq_of_cyclicEdges (by omega) (polygonBoxCorner_injective hu b₁)
    (polygonBoxCorner_injective hv b₁) hEdges hRoot hEast
  refine ⟨polygonCornerAt_injective ?_, rfl⟩
  funext a
  exact sub_left_injective (congrFun hVertices a)

end PEPSProofs.ReadoutBorn
