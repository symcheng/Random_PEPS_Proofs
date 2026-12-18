import PEPSProofs.ReadoutContourCountDualCycle
import PEPSProofs.ReadoutContourCountCycleOrientation

/-! The canonical contour origin is the lower-left corner of the
first selected cell. For an actual hole its occupied anchor therefore
determines the absolute origin of its relative polygon word. -/

open ManyBody (SquareLatticeVertex)
open SimpleGraph

namespace PEPSProofs.ReadoutBorn

variable {w h : ℕ}

/-- Lower-left corner of a cell. -/
def cellLowerCorner (v : SquareLatticeVertex w h) : DualCorner w h :=
  dualCornerAt v.1.val v.2.val v.1.isLt.le v.2.isLt.le

theorem cellLowerCorner_lex_le_iff {v u : SquareLatticeVertex w h} :
    toLex (cellLowerCorner v) ≤ toLex (cellLowerCorner u) ↔ toLex v ≤ toLex u := by
  simp only [Prod.Lex.toLex_le_toLex, Fin.lt_def, Fin.le_iff_val_le_val, Fin.ext_iff]
  rfl

private theorem cell_of_boxCellBit_ne_zero (S : Finset (SquareLatticeVertex w h)) {x y : ℕ}
    (hb : boxCellBit S x y ≠ 0) : ∃ v ∈ S, v.1.val = x ∧ v.2.val = y := by
  unfold boxCellBit at hb
  split at hb
  · next hx =>
    split at hb
    · next hy =>
      split at hb
      · next hv => exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hv, rfl, rfl⟩
      · exact (hb rfl).elim
    · exact (hb rfl).elim
  · exact (hb rfl).elim

private theorem cell_before_east_boundary (S : Finset (SquareLatticeVertex w h)) {a b : DualCorner w h}
    (e : (contourDualGraph w h (boxCellContour S)).Adj a b) (he : IsGridEast a b) :
    ∃ v ∈ S, toLex (cellLowerCorner v) ≤ toLex a := by
  have hx : a.1.val < w := by
    have hb := b.1.isLt
    have hh := he.1
    omega
  have hA : dualCornerAt (w := w) (h := h) a.1.val a.2.val hx.le (Nat.le_of_lt_succ a.2.isLt) = a := rfl
  have hB : dualCornerAt (w := w) (h := h) (a.1.val + 1) a.2.val (by omega)
      (Nat.le_of_lt_succ a.2.isLt) = b := Prod.ext (Fin.ext he.1) he.2
  have hbit : (boxCellContour S).horizontal a.1.val a.2.val ≠ 0 := by
    rw [← dualHorizontal_boxCellContour, dualHorizontal_ne_zero_iff _ hx (Nat.le_of_lt_succ a.2.isLt), hA, hB]
    exact e
  change boxCellBit S a.1.val a.2.val +
    (if a.2.val = 0 then 0 else boxCellBit S a.1.val (a.2.val - 1)) ≠ 0 at hbit
  by_cases hSame : boxCellBit S a.1.val a.2.val = 0
  · have hOther : boxCellBit S a.1.val (a.2.val - 1) ≠ 0 := by
      by_contra hh
      exact hbit (by simp [hSame, hh])
    obtain ⟨v, hv, hX, hY⟩ := cell_of_boxCellBit_ne_zero S hOther
    refine ⟨v, hv, Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨Fin.ext hX, ?_⟩)⟩
    change v.2.val ≤ a.2.val
    omega
  · obtain ⟨v, hv, hX, hY⟩ := cell_of_boxCellBit_ne_zero S hSame
    refine ⟨v, hv, le_of_eq ?_⟩
    exact congrArg toLex (Prod.ext (Fin.ext hX) (Fin.ext hY))

private theorem first_cell_has_left_boundary (S : Finset (SquareLatticeVertex w h)) {v : SquareLatticeVertex w h}
    (hv : v ∈ S) (hFirst : ∀ u ∈ S, toLex v ≤ toLex u) :
    ∃ u, (contourDualGraph w h (boxCellContour S)).Adj (cellLowerCorner v) u := by
  have hX : v.1.val ≤ w := v.1.isLt.le
  have hY : v.2.val < h := v.2.isLt
  have hCell : boxCellBit S v.1.val v.2.val = 1 := by simp [boxCellBit, v.1.isLt, hY, hv]
  have hBit : (boxCellContour S).vertical v.1.val v.2.val = 1 := by
    change boxCellBit S v.1.val v.2.val + (if v.1.val = 0 then 0
      else boxCellBit S (v.1.val - 1) v.2.val) = 1
    rw [hCell]
    split
    · simp
    · next hNonzero =>
      have hx : v.1.val - 1 < w := by omega
      have hNo : (⟨v.1.val - 1, hx⟩, v.2) ∉ S := fun hm ↦ by
        apply (not_le_of_gt ?_) (hFirst _ hm)
        exact Prod.Lex.left _ _ (show v.1.val - 1 < v.1.val by omega)
      simp [boxCellBit, hx, hY, hNo]
  have he := (dualVertical_ne_zero_iff (contourDualGraph w h (boxCellContour S)) hX hY).mp (by
    rw [dualVertical_boxCellContour, hBit]
    exact one_ne_zero)
  exact ⟨_, he⟩

/-- On a canonical contour of a filled component, the first occupied
cell determines the contour origin without inspecting the rest of the word. -/
theorem boxContour_origin_eq_first_cell (S : Finset (SquareLatticeVertex w h)) {a : DualCorner w h}
    (p : (contourDualGraph w h (boxCellContour S)).Walk a a) (hp : p.IsCycle)
    (hGraph : trailEdgeGraph p = contourDualGraph w h (boxCellContour S))
    (hMin : ∀ u ∈ p.support, toLex a ≤ toLex u) (hEast : IsGridEast a p.snd) :
    ∃ v ∈ S, (∀ u ∈ S, toLex v ≤ toLex u) ∧ a = cellLowerCorner v := by
  obtain ⟨v, hv, hBefore⟩ := cell_before_east_boundary S (p.adj_snd hp.not_nil) hEast
  obtain ⟨m, hm, hFirst⟩ := Finset.exists_min_image S toLex ⟨v, hv⟩
  obtain ⟨u, he⟩ := first_cell_has_left_boundary S hm hFirst
  rw [← hGraph, trailEdgeGraph_adj_iff p] at he
  have hmIn := p.fst_mem_support_of_mem_edges he
  refine ⟨m, hm, hFirst, toLex.injective (le_antisymm (hMin _ hmIn) ?_)⟩
  exact (cellLowerCorner_lex_le_iff.mpr (hFirst v hv)).trans hBefore

end PEPSProofs.ReadoutBorn
