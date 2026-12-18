import PEPSProofs.ReadoutContourCountWeightedBox

/-! A simple contour with a prescribed lexicographic minimum and exit
heading gives one distinct lattice traversal for every root and orientation. -/

namespace PEPSProofs.ReadoutBorn

structure CanonicalContourCoordinates (q : ℕ) where
  vertices : Fin (q + 1) → ℤ × ℤ
  vertices_injective : Function.Injective vertices
  origin : vertices 0 = 0
  east : vertices 1 = (1, 0)
  north : vertices (-1) = (0, 1)
  min_vertex : ∀ i, toLex (0 : ℤ × ℤ) ≤ toLex (vertices i)

namespace CanonicalContourCoordinates

variable {q : ℕ}

/-- A cyclic change of root, with the two possible traversal directions. -/
def reindex (reverse : Bool) (root j : Fin (q + 1)) : Fin (q + 1) :=
  root + if reverse then -j else j

/-- The new index for the canonical minimum. -/
def minimumIndex (reverse : Bool) (root : Fin (q + 1)) : Fin (q + 1) :=
  if reverse then root else -root

theorem reindex_minimumIndex (reverse : Bool) (root : Fin (q + 1)) :
    reindex reverse root (minimumIndex reverse root) = 0 := by
  cases reverse <;> simp [reindex, minimumIndex]

theorem reindex_minimumIndex_add_one (reverse : Bool) (root : Fin (q + 1)) :
    reindex reverse root (minimumIndex reverse root + 1) = if reverse then -1 else 1 := by
  cases reverse <;> simp [reindex, minimumIndex]

theorem reindex_injective (reverse : Bool) (root : Fin (q + 1)) :
    Function.Injective (reindex reverse root) := by
  cases reverse <;> intro u v h <;> simpa [reindex] using h

theorem reindex_surjective (reverse : Bool) (root : Fin (q + 1)) :
    Function.Surjective (reindex reverse root) :=
  Finite.surjective_of_injective (reindex_injective reverse root)

/-- The traversal translated so that its chosen root is the origin. -/
def rootedTraversal (C : CanonicalContourCoordinates q) (reverse : Bool)
    (root : Fin (q + 1)) (j : Fin (q + 1)) : ℤ × ℤ :=
  C.vertices (reindex reverse root j) - C.vertices root

theorem rootedTraversal_injective (C : CanonicalContourCoordinates q) (reverse : Bool)
    (root : Fin (q + 1)) : Function.Injective (C.rootedTraversal reverse root) := by
  intro i j h
  exact reindex_injective reverse root (C.vertices_injective (sub_left_inj.mp h))

theorem rootedTraversal_zero (C : CanonicalContourCoordinates q) (reverse : Bool)
    (root : Fin (q + 1)) : C.rootedTraversal reverse root 0 = 0 := by
  simp [rootedTraversal, reindex]

theorem rootedTraversal_minimumIndex (C : CanonicalContourCoordinates q) (reverse : Bool)
    (root : Fin (q + 1)) :
    C.rootedTraversal reverse root (minimumIndex reverse root) = -C.vertices root := by
  simp [rootedTraversal, reindex_minimumIndex, C.origin]

theorem rootedTraversal_minimum (C : CanonicalContourCoordinates q) (reverse : Bool)
    (root j : Fin (q + 1)) :
    toLex (-C.vertices root) ≤ toLex (C.rootedTraversal reverse root j) := by
  have h := C.min_vertex (reindex reverse root j)
  simp only [Prod.Lex.toLex_le_toLex] at h ⊢
  simp only [rootedTraversal, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] at ⊢
  change 0 < (C.vertices (reindex reverse root j)).1 ∨
    0 = (C.vertices (reindex reverse root j)).1 ∧
      0 ≤ (C.vertices (reindex reverse root j)).2 at h
  rcases h with h | ⟨hx, hy⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem eq_of_vertices_eq {C C' : CanonicalContourCoordinates q}
    (h : C.vertices = C'.vertices) : C = C' := by
  cases C
  cases C'
  cases h
  rfl

/-- The translated traversal determines its canonical contour, choice of
direction, and root index. The minimum vertex and its outgoing direction
recover the canonical starting point and the orientation. -/
theorem rootedTraversal_inj :
    Function.Injective (fun x : CanonicalContourCoordinates q × Bool × Fin (q + 1) ↦
      x.1.rootedTraversal x.2.1 x.2.2) := by
  intro ⟨C, reverse, root⟩ ⟨C', reverse', root'⟩ h
  change C.rootedTraversal reverse root = C'.rootedTraversal reverse' root' at h
  have hRoots : C.vertices root = C'.vertices root' := by
    apply neg_injective
    apply toLex.injective
    apply le_antisymm
    · rw [← C'.rootedTraversal_minimumIndex reverse' root', ← h]
      exact C.rootedTraversal_minimum reverse root _
    · rw [← C.rootedTraversal_minimumIndex reverse root, h]
      exact C'.rootedTraversal_minimum reverse' root' _
  have hIndex : minimumIndex reverse root = minimumIndex reverse' root' := by
    apply C'.rootedTraversal_injective reverse' root'
    rw [← h, C.rootedTraversal_minimumIndex, h, C'.rootedTraversal_minimumIndex, hRoots]
  have hReverse : reverse = reverse' := by
    have hNext := congrFun h (minimumIndex reverse root + 1)
    rw [show minimumIndex reverse root + 1 = minimumIndex reverse' root' + 1 from
      congrArg (· + 1) hIndex] at hNext
    rw [← hIndex] at hNext
    conv at hNext => rhs; rw [hIndex]
    simp only [rootedTraversal, reindex_minimumIndex_add_one, hRoots] at hNext
    have hh := sub_left_inj.mp hNext
    cases reverse <;> cases reverse' <;>
      simp [C.east, C.north, C'.east, C'.north] at hh ⊢
  subst reverse'
  have hRoot : root = root' := by
    cases reverse <;> simpa [minimumIndex] using hIndex
  subst root'
  have hVertices : C.vertices = C'.vertices := by
    funext j
    obtain ⟨i, rfl⟩ := reindex_surjective reverse root j
    exact sub_left_inj.mp (by simpa only [rootedTraversal, hRoots] using congrFun h i)
  rw [eq_of_vertices_eq hVertices]

end CanonicalContourCoordinates

/-- The polygon vertices, including the starting point and omitting the
repeated endpoint of the final edge. -/
def polygonCorners {k : ℕ} (word : Fin k → Fin 3) : List (ℤ × ℤ) :=
  ((List.ofFn word).scanl turn 0).scanl (fun v d ↦ v + step d) 0

@[simp] theorem length_polygonCorners {k : ℕ} (word : Fin k → Fin 3) :
    (polygonCorners word).length = k + 2 := by simp [polygonCorners, Nat.add_assoc]

theorem polygonCorners_start {k : ℕ} (word : Fin k → Fin 3) :
    (0 : ℤ × ℤ) :: (polygonCorners word).tail = polygonCorners word := by
  unfold polygonCorners
  have hs := List.cons_head_tail (l := ((List.ofFn word).scanl turn 0).scanl
    (fun v d ↦ v + step d) (0 : ℤ × ℤ)) List.scanl_ne_nil
  rw [List.head_scanl] at hs
  exact hs

theorem polygonVertices_eq_polygonCorners_tail {k : ℕ} {word : Fin k → Fin 3}
    (hw : isPolygon word) : polygonVertices word = (polygonCorners word).tail ++ [0] := by
  have hShape : ∃ v, polygonVertices word = (polygonCorners word).tail ++ [v] := by
    unfold polygonVertices polygonDirections polygonCorners
    rw [List.scanl_append, List.tail_append_of_ne_nil List.scanl_ne_nil]
    simp only [List.scanl_singleton, List.tail_cons]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hShape
  have hClose := hw.1
  rw [hv] at hClose
  have hz : v = 0 := by
    change v = (0, 0)
    simpa using hClose
  rw [hv, hz]

theorem polygonCorners_nodup {k : ℕ} {word : Fin k → Fin 3} (hw : isPolygon word) :
    (polygonCorners word).Nodup := by
  have hn := hw.2.1
  rw [polygonVertices_eq_polygonCorners_tail hw, List.nodup_append_comm] at hn
  rw [← polygonCorners_start word]
  exact hn

theorem polygonCorners_min {k : ℕ} {word : Fin k → Fin 3} (hw : isPolygon word)
    {v : ℤ × ℤ} (hv : v ∈ polygonCorners word) : toLex (0 : ℤ × ℤ) ≤ toLex v := by
  rw [← polygonCorners_start word, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact le_rfl
  have h := hw.2.2 v (by
    rw [polygonVertices_eq_polygonCorners_tail hw, List.mem_append]
    exact Or.inl hv)
  apply Prod.Lex.toLex_le_toLex.mpr
  exact h.imp id (fun ⟨hx, hy⟩ ↦ ⟨hx.symm, hy⟩)

theorem polygonCorners_foldl {k : ℕ} {word : Fin k → Fin 3} (hw : isPolygon word) :
    ((List.ofFn word).scanl turn 0).foldl (fun v d ↦ v + step d) 0 = ((0, 1) : ℤ × ℤ) := by
  have hClose := hw.1
  unfold polygonVertices polygonDirections at hClose
  rw [List.scanl_append, List.tail_append_of_ne_nil List.scanl_ne_nil] at hClose
  have hSum : ((List.ofFn word).scanl turn 0).foldl (fun v d ↦ v + step d) (0 : ℤ × ℤ) +
      step 3 = 0 := by
    simp only [List.scanl_singleton, List.tail_cons, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.some.injEq] at hClose
    exact hClose
  rw [eq_neg_of_add_eq_zero_left hSum]
  decide +kernel

/-- The same list indexed modulo its perimeter. -/
def polygonCornerAt {k : ℕ} (word : Fin k → Fin 3) (i : Fin (k + 2)) : ℤ × ℤ :=
  (polygonCorners word)[i.val]'(by simpa only [length_polygonCorners] using i.isLt)

theorem polygonCornerAt_zero {k : ℕ} (word : Fin k → Fin 3) :
    polygonCornerAt word 0 = 0 := by
  exact List.getElem_scanl_zero

theorem polygonCornerAt_one {k : ℕ} (word : Fin k → Fin 3) :
    polygonCornerAt word 1 = (1, 0) := by
  have hi : (1 : Fin (k + 2)).val = 1 := Fin.val_one _
  unfold polygonCornerAt polygonCorners
  simp only [hi, List.getElem_succ_scanl, List.getElem_scanl_zero, zero_add]
  decide +kernel

theorem polygonCornerAt_neg_one {k : ℕ} {word : Fin k → Fin 3} (hw : isPolygon word) :
    polygonCornerAt word (-1) = (0, 1) := by
  have hi : (-1 : Fin (k + 2)) = Fin.last (k + 1) := neg_eq_iff_eq_neg.mpr (Fin.neg_last _).symm
  unfold polygonCornerAt
  rw [hi]
  have hLast := List.getLast_eq_getElem (l := polygonCorners word) List.scanl_ne_nil
  have hSub : k + 2 - 1 = k + 1 := by omega
  simp only [length_polygonCorners, hSub] at hLast
  simp only [Fin.val_last]
  rw [← hLast]
  exact (List.getLast_scanl List.scanl_ne_nil).trans (polygonCorners_foldl hw)

private theorem scanl_injective_right {α β : Type*} (f : α → β → α)
    (h : ∀ x, Function.Injective (f x)) (start : α) : Function.Injective (List.scanl f start) := by
  intro xs ys he
  induction xs generalizing ys start with
  | nil =>
    have hLen := congrArg List.length he
    simpa using hLen
  | cons a as ih =>
    cases ys with
    | nil =>
      have hLen := congrArg List.length he
      simp at hLen
    | cons b bs =>
      simp only [List.scanl_cons, List.cons.injEq, true_and] at he
      have hab : a = b := h start (by
        simpa only [List.head?_scanl, Option.some.injEq] using congrArg List.head? he)
      subst b
      rw [ih (f start a) he]

theorem step_injective : Function.Injective step := by
  change ∀ a b : Fin 4, step a = step b → a = b
  decide +kernel

theorem turn_injective (d : Fin 4) : Function.Injective (turn d) := by
  have h : ∀ d : Fin 4, ∀ a b : Fin 3, turn d a = turn d b → a = b := by decide +kernel
  exact h d

theorem polygonCorners_injective {k : ℕ} : Function.Injective (polygonCorners (k := k)) := by
  intro a b h
  apply List.ofFn_injective
  apply scanl_injective_right turn turn_injective 0
  apply scanl_injective_right (fun v d ↦ v + step d) (fun v _ _ h' ↦
    step_injective (add_left_cancel h')) 0
  exact h

theorem polygonCornerAt_injective {k : ℕ} : Function.Injective (polygonCornerAt (k := k)) := by
  intro a b h
  apply polygonCorners_injective
  apply List.ext_getElem
  · simp
  · intro i hi _
    exact congrFun h ⟨i, by simpa only [length_polygonCorners] using hi⟩

/-- The paper's canonical polygon word interpreted as cyclic coordinates. -/
def polygonCanonicalCoordinates {k : ℕ} {word : Fin k → Fin 3}
    (hw : isPolygon word) : CanonicalContourCoordinates (k + 1) where
  vertices := polygonCornerAt word
  vertices_injective := by
    intro i j h
    apply Fin.ext
    exact (polygonCorners_nodup hw).getElem_inj_iff.mp h
  origin := polygonCornerAt_zero word
  east := polygonCornerAt_one word
  north := polygonCornerAt_neg_one hw
  min_vertex := fun i ↦ polygonCorners_min hw (List.getElem_mem _)

/-- Translating any of the (2(2n+4)) directed rootings of a canonically
encoded polygon gives mutually distinct rooted lattice traversals. -/
def polygonDirectedTraversal (n : ℕ) (x : PolygonWord n × Bool × Fin (2 * n + 4)) :
    Fin (2 * n + 4) → ℤ × ℤ :=
  (polygonCanonicalCoordinates x.1.property).rootedTraversal x.2.1 x.2.2

theorem polygonDirectedTraversal_injective (n : ℕ) :
    Function.Injective (polygonDirectedTraversal n) := by
  intro ⟨w, reverse, root⟩ ⟨w', reverse', root'⟩ h
  have heq := CanonicalContourCoordinates.rootedTraversal_inj
    (a₁ := (polygonCanonicalCoordinates w.property, reverse, root))
    (a₂ := (polygonCanonicalCoordinates w'.property, reverse', root')) h
  simp only [Prod.mk.injEq] at heq ⊢
  exact ⟨Subtype.ext (polygonCornerAt_injective (congrArg
    CanonicalContourCoordinates.vertices heq.1)), heq.2⟩

theorem card_polygonDirectedTraversals (n : ℕ) :
    (Finset.univ.image (polygonDirectedTraversal n)).card =
      2 * (2 * n + 4) * elementaryPolygonCount n := by
  classical
  rw [Finset.card_image_of_injective _ (polygonDirectedTraversal_injective n)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    card_polygonWord]
  exact Nat.mul_comm _ _

end PEPSProofs.ReadoutBorn
