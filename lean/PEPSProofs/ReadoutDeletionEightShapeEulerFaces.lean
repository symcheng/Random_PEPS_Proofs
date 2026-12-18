import PEPSProofs.ReadoutDeletionEightShapeEulerRank
import PEPSProofs.ReadoutDeletionEightShapeEulerCorners
import PEPSProofs.ReadoutContourCountRankedCode
import Mathlib.Data.Finset.SymmDiff

/-! An occupied square is a face. Each bounded empty component is one more
face. Color all such faces independently and fix the exterior to zero. -/

open ManyBody (SquareLatticeVertex squareLatticeGraph)
open SimpleGraph
open scoped symmDiff

noncomputable section

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

private abbrev BoxFace (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S) :=
  S ⊕ {C : BoxEmptyComponent S // C ≠ E}

private def boxFaceAt (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S)
    (a : SquareLatticeVertex w h) : Option (BoxFace S E) := by
  classical
  exact if ha : a ∈ S then some (.inl ⟨a, ha⟩) else
    let C := ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ).connectedComponentMk ⟨a, ha⟩
    if hCE : C ≠ E then some (.inr ⟨C, hCE⟩) else none

private theorem boxFaceAt_onto (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S)
    (j : BoxFace S E) : ∃ a, boxFaceAt S E a = some j := by
  classical
  cases j with
  | inl a => exact ⟨a.val, by simp [boxFaceAt, a.property]⟩
  | inr C =>
    obtain ⟨a, ha⟩ := C.val.nonempty_supp
    have he := (ConnectedComponent.mem_supp_iff _ _).mp ha
    have hn : a.val ∉ S := a.property
    exact ⟨a.val, by simp [boxFaceAt, hn, he, C.property]⟩

private theorem boxFaceAt_eq_of_empty_adj (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S)
    {a b : SquareLatticeVertex w h} (ha : a ∉ S) (hb : b ∉ S) (e : (squareLatticeGraph w h).Adj a b) :
    boxFaceAt S E a = boxFaceAt S E b := by
  classical
  let G := (squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))ᶜ
  have he : G.connectedComponentMk ⟨a, ha⟩ = G.connectedComponentMk ⟨b, hb⟩ :=
    ConnectedComponent.sound (show G.Adj ⟨a, ha⟩ ⟨b, hb⟩ from e).reachable
  simp only [boxFaceAt, dite_eq_right ha, dite_eq_right hb]
  exact congrArg (fun C : BoxEmptyComponent S ↦
    if hCE : C ≠ E then some (Sum.inr ⟨C, hCE⟩ : BoxFace S E) else none) he

private theorem boxFaceAt_eq_none_of_exterior (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S)
    {a : SquareLatticeVertex w h} (ha : a ∈ complementaryRegion E) : boxFaceAt S E a = none := by
  classical
  obtain ⟨b, hb, rfl⟩ := ha
  have he := (ConnectedComponent.mem_supp_iff _ _).mp hb
  have hn : b.val ∉ S := b.property
  simp [boxFaceAt, hn, he]

private def coloredFaceCells (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S)
    (f : BoxFace S E → Bool) : Finset (SquareLatticeVertex w h) :=
  Finset.univ.filter fun a ↦ (boxFaceAt S E a).elim false f = true

private theorem coloredFaceCells_inj (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S) :
    Function.Injective (coloredFaceCells S E) := by
  intro f g he
  funext j
  obtain ⟨a, ha⟩ := boxFaceAt_onto S E j
  have hm := Finset.ext_iff.mp he a
  simpa [coloredFaceCells, ha] using hm

private theorem coloredFaceCells_padding (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S)
    (hFrame : ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E) (f : BoxFace S E → Bool) :
    HasCellPadding (coloredFaceCells S E f) := by
  intro a ha
  have hNotFrame : ¬ IsCellOnFrame a := by
    intro h
    have he := boxFaceAt_eq_none_of_exterior S E (hFrame a h)
    simp [coloredFaceCells, he] at ha
  unfold IsCellOnFrame at hNotFrame
  have hx := a.1.isLt
  have hy := a.2.isLt
  omega

private def faceBoundary (S : Finset (SquareLatticeVertex w h)) : SimpleGraph (DualCorner w h) :=
  contourDualGraph w h (boxCellContour S)

private theorem faceBoundary_even (S : Finset (SquareLatticeVertex w h)) (v : DualCorner w h) :
    Even (Nat.card ((faceBoundary S).neighborSet v)) := by
  unfold faceBoundary
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact boxCellContour_even_degree S v

private theorem faceBoundary_diff_le_skeleton
    (S : Finset (SquareLatticeVertex w h)) (E : BoxEmptyComponent S)
    (hFrame : ∀ a, IsCellOnFrame a → a ∈ complementaryRegion E) (f g : BoxFace S E → Bool) :
    faceBoundary (coloredFaceCells S E f ∆ coloredFaceCells S E g) ≤ readoutEightBoxSkeleton S := by
  classical
  let D := coloredFaceCells S E f ∆ coloredFaceCells S E g
  have hPad : HasCellPadding D := by
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact coloredFaceCells_padding S E hFrame f a ha
    · exact coloredFaceCells_padding S E hFrame g a ha
  intro u v e
  obtain ⟨a, b, hab, he⟩ := exists_primalDualEdge D hPad e
  by_cases ha : a ∈ S
  · exact ⟨a, ha, b, hab, he⟩
  by_cases hb : b ∈ S
  · exact ⟨b, hb, a, hab.symm, (primalDualEdge_swap b a).trans he⟩
  have hAB := boxFaceAt_eq_of_empty_adj S E ha hb hab
  have hSame : a ∈ D ↔ b ∈ D := by simp [D, Finset.mem_symmDiff, coloredFaceCells, hAB]
  have hNot : a ∈ D ↔ b ∉ D := (primalDualEdge_mem_iff D hab).mp (he.symm ▸ SimpleGraph.mem_edgeFinset.mpr e)
  tauto

private theorem faceBoundary_symmDiff_mem (S T : Finset (SquareLatticeVertex w h))
    (hS : HasCellPadding S) (hT : HasCellPadding T) {e : Sym2 (DualCorner w h)}
    (he : e ∈ (faceBoundary (S ∆ T)).edgeSet) :
    e ∈ (faceBoundary S).edgeSet ↔ e ∉ (faceBoundary T).edgeSet := by
  have hPad : HasCellPadding (S ∆ T) := by
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hS a ha
    · exact hT a ha
  obtain ⟨u, v⟩ := e
  change s(u,v) ∈ (faceBoundary (S ∆ T)).edgeSet at he
  change s(u,v) ∈ (faceBoundary S).edgeSet ↔ s(u,v) ∉ (faceBoundary T).edgeSet
  obtain ⟨a, b, hab, hAB⟩ := exists_primalDualEdge (S ∆ T) hPad he
  rw [← hAB] at he ⊢
  simp only [← SimpleGraph.mem_edgeFinset, faceBoundary, primalDualEdge_mem_iff _ hab, Finset.mem_symmDiff] at he ⊢
  tauto

/-- The number of occupied cells and internal complementary faces fits in
the cycle rank of the actual occupied square complex. -/
theorem readoutEight_boxFaces_add_corners_le_edges
    (S : Finset (SquareLatticeVertex w h)) (hPad : HasCellPadding S)
    (hConn : ((squareLatticeGraph w h).induce (S : Set (SquareLatticeVertex w h))).Connected)
    (hw : 0 < w) (hh : 0 < h) :
    S.card + (Nat.card (BoxEmptyComponent S) - 1) + (readoutEightBoxCornerVertices S).card ≤
      (readoutEightBoxSkeleton S).edgeFinset.card + 1 := by
  classical
  obtain ⟨E, hFrame⟩ := exists_boxExteriorComponent S hw hh hPad
  let F := BoxFace S E
  let _ : Fintype (BoxEmptyComponent S) := Fintype.ofFinite _
  have hF : Fintype.card F = S.card + (Nat.card (BoxEmptyComponent S) - 1) := by
    change Fintype.card (BoxFace S E) = _
    rw [Fintype.card_sum, Fintype.card_coe, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (· = E), Fintype.card_subtype_eq]
  rw [← hF]
  let cell := coloredFaceCells S E
  refine readoutEight_faceCard_add_vertices_le_edges (readoutEightBoxSkeleton S) _
    (readoutEight_boxSkeleton_support_subset S) (readoutEight_boxSkeleton_connected S hPad hConn)
    (fun f : F → Bool ↦ faceBoundary (cell f)) (fun f g ↦ faceBoundary (cell f ∆ cell g))
    (faceBoundary_diff_le_skeleton S E hFrame) ?_ ?_ ?_
  · exact fun f g v ↦ faceBoundary_even (cell f ∆ cell g) v
  · intro f g he
    exact contourDualGraph_nonempty _ (Finset.symmDiff_nonempty.mpr (fun h ↦ he (coloredFaceCells_inj S E h)))
  · intro f g e he
    exact faceBoundary_symmDiff_mem _ _ (coloredFaceCells_padding S E hFrame f) (coloredFaceCells_padding S E hFrame g) he

end PEPSProofs.ReadoutBorn
