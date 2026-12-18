import PEPSProofs.ReadoutDeletionEightShapeGeometry
import PEPSProofs.ReadoutDeletionEightShapeWord
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Ternary windows realized by a torus support satisfy the exact local
admissibility tests in the rational certificate. -/

open TNLean.PEPS (TorusVertex torusGraph torusGraph_adj
  torusHorizontalNeighbor torusVerticalNeighbor)

namespace PEPSProofs.ReadoutBorn

def readoutEightWindowPosition : Fin 9 → ℤ × ℤ :=
  ![(-1,-1), (0,-1), (1,-1), (-1,0), (0,0), (1,0), (-1,1), (0,1), (1,1)]

private theorem readoutEight_windowPosition_mem (i : Fin 9) :
    readoutEightWindowPosition i ∈ readoutEightWindowOffsets 1 := by
  fin_cases i <;> decide

variable {L : ℕ} [NeZero L] [Fact (1 < L)]

def readoutEightTorusWindowVertex (x : TorusVertex L L) (i : Fin 9) : TorusVertex L L :=
  x + readoutEightTorusOffset (readoutEightWindowPosition i)

omit [NeZero L] [Fact (1 < L)] in
@[simp] theorem readoutEight_torusWindowVertex_center (x : TorusVertex L L) :
    readoutEightTorusWindowVertex x 4 = x := by
  ext <;> simp [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset]

def readoutEightTorusColor (S : Finset (TorusVertex L L)) (x : TorusVertex L L) : Fin 3 :=
  if x ∈ S then 1 else if x ∈ closedSupportNeighborhood (torusGraph L L) S then 0 else 2

def readoutEightTorusWord (S : Finset (TorusVertex L L)) (x : TorusVertex L L) : Fin 9 → Fin 3 :=
  fun i ↦ readoutEightTorusColor S (readoutEightTorusWindowVertex x i)

@[simp] theorem readoutEight_torusColor_eq_one_iff (S : Finset (TorusVertex L L)) (x : TorusVertex L L) :
    readoutEightTorusColor S x = 1 ↔ x ∈ S := by
  unfold readoutEightTorusColor
  split_ifs <;> simp_all

@[simp] theorem readoutEight_torusColor_eq_two_iff (S : Finset (TorusVertex L L)) (x : TorusVertex L L) :
    readoutEightTorusColor S x = 2 ↔ x ∉ closedSupportNeighborhood (torusGraph L L) S := by
  unfold readoutEightTorusColor
  split_ifs with hS hW
  · have hClosed := (mem_closedSupportNeighborhood_iff (torusGraph L L)).2 (Or.inl hS)
    simp [hClosed]
  · simp [hW]
  · simp [hW]

private theorem readoutEight_torusWindowVertex_adj (x : TorusVertex L L) {e : Fin 9 × Fin 9}
    (he : e ∈ readoutEightWindowBonds) :
    (torusGraph L L).Adj (readoutEightTorusWindowVertex x e.1) (readoutEightTorusWindowVertex x e.2) := by
  simp only [readoutEightWindowBonds, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset, torusGraph_adj,
      torusHorizontalNeighbor, torusVerticalNeighbor, add_assoc]

theorem readoutEight_torusWindowVertex_contains_adj {x y : TorusVertex L L}
    (h : (torusGraph L L).Adj x y) :
    ∃ i ∈ readoutEightWindowSides, readoutEightTorusWindowVertex x i = y := by
  rw [torusGraph_adj, torusHorizontalNeighbor, torusVerticalNeighbor] at h
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · refine ⟨5, by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset] using hx
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset] using hy
  · refine ⟨3, by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset, sub_eq_add_neg] using
        (eq_sub_iff_add_eq.mpr hx).symm
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset] using hy
  · refine ⟨7, by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset] using hx
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset] using hy
  · refine ⟨1, by decide, Prod.ext ?_ ?_⟩
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset] using hx
    · simpa [readoutEightTorusWindowVertex, readoutEightWindowPosition, readoutEightTorusOffset, sub_eq_add_neg] using
        (eq_sub_iff_add_eq.mpr hy).symm

private theorem readoutEight_nonfree_has_occupied_neighbor (S : Finset (TorusVertex L L))
    (hConn : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    (hSize : 2 ≤ S.card) {x : TorusVertex L L}
    (hx : x ∈ closedSupportNeighborhood (torusGraph L L) S) :
    ∃ y ∈ S, (torusGraph L L).Adj x y := by
  rcases (mem_closedSupportNeighborhood_iff (torusGraph L L)).1 hx with hx | ⟨y, hy, hAdj⟩
  · have hDistinct : ∃ y ∈ S, y ≠ x := by
      by_contra! h
      have hSub : S ⊆ {x} := fun y hy ↦ Finset.mem_singleton.mpr (h y hy)
      have := Finset.card_le_card hSub
      simp at this
      omega
    obtain ⟨y, hy, hne⟩ := hDistinct
    obtain ⟨walk⟩ := hConn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have hne' : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h ↦ hne (congrArg Subtype.val h).symm
    exact ⟨walk.snd.val, walk.snd.property, walk.adj_snd (walk.not_nil_of_ne hne')⟩
  · exact ⟨y, hy, hAdj.symm⟩

/-- The actual colors in every window of a connected nonsingleton torus
support pass the local witness's admissibility filter. -/
theorem readoutEight_torusWord_valid (S : Finset (TorusVertex L L))
    (hConn : ((torusGraph L L).induce (S : Set (TorusVertex L L))).Connected)
    (hSize : 2 ≤ S.card) (x : TorusVertex L L) :
    readoutEightWindowValid (readoutEightTorusWord S x) = true := by
  unfold readoutEightWindowValid
  rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true]
  constructor
  · intro e he
    have hAdj := readoutEight_torusWindowVertex_adj x he
    have hBoth {a b : TorusVertex L L} (hab : (torusGraph L L).Adj a b) :
        ¬ (readoutEightTorusColor S a = 1 ∧ readoutEightTorusColor S b = 2) := by
      rintro ⟨ha, hb⟩
      rw [readoutEight_torusColor_eq_one_iff] at ha
      rw [readoutEight_torusColor_eq_two_iff] at hb
      exact hb ((mem_closedSupportNeighborhood_iff (torusGraph L L)).2 (Or.inr ⟨a, ha, hab⟩))
    have hReverse : ¬ (readoutEightTorusWord S x e.1 = 2 ∧ readoutEightTorusWord S x e.2 = 1) :=
      fun h ↦ hBoth hAdj.symm ⟨h.2, h.1⟩
    intro hBad
    rcases e with ⟨i, j⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hBad
    exact hBad.elim (hBoth hAdj) hReverse
  · by_cases hx : x ∈ closedSupportNeighborhood (torusGraph L L) S
    · obtain ⟨y, hy, hAdj⟩ := readoutEight_nonfree_has_occupied_neighbor S hConn hSize hx
      obtain ⟨i, hi, hEq⟩ := readoutEight_torusWindowVertex_contains_adj hAdj
      right
      apply List.any_eq_true.mpr
      exact ⟨i, hi, by simp [readoutEightTorusWord, hEq, hy]⟩
    · left
      simp [readoutEightTorusWord, hx]

/-- An inactive window has no occupied or outer-ring square. -/
theorem readoutEight_torusWord_eq_free_of_not_active (S : Finset (TorusVertex L L))
    (x : TorusVertex L L) (hx : x ∉ readoutEightActiveWindows S) :
    readoutEightTorusWord S x = fun _ ↦ 2 := by
  funext i
  apply (readoutEight_torusColor_eq_two_iff S _).2
  intro hy
  apply hx
  exact (mem_readoutEightActiveWindows_iff S x).2
    ⟨readoutEightWindowPosition i, readoutEight_windowPosition_mem i, hy⟩

end PEPSProofs.ReadoutBorn
