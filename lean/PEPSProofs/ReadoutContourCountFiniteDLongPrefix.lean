import PEPSProofs.ReadoutContourCountFiniteDLongPatterns
import PEPSProofs.ReadoutContourCountFiniteDPolygonSeries

/-! The exact finite prefix can be checked by a pruned traversal.
An invalid lexicographic vertex or repeated vertex kills a branch
before its descendants are generated. -/

namespace PEPSProofs.ReadoutBorn

private abbrev GridTurnState := Fin 4 × (ℤ × ℤ)

private def cornerInHalfPlane (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∨ p.1 = 0 ∧ 0 ≤ p.2

private instance (p : ℤ × ℤ) : Decidable (cornerInHalfPlane p) := by
  unfold cornerInHalfPlane
  infer_instance

private def prunedContourWords : ℕ → GridTurnState → List (ℤ × ℤ) → List (List (Fin 3))
  | 0, s, _ => if s.2 = (0, 1) then [[]] else []
  | k + 1, s, used => (List.finRange 3).flatMap fun r ↦
    let next := advanceTurn s r
    if cornerInHalfPlane next.2 ∧ next.2 ∉ used then
      (prunedContourWords k next (next.2 :: used)).map (List.cons r)
    else []

/-- Evaluate the pruned traversal without materializing the words. -/
def prunedContourCount : ℕ → GridTurnState → List (ℤ × ℤ) → ℕ
  | 0, s, _ => if s.2 = (0, 1) then 1 else 0
  | k + 1, s, used => ((List.finRange 3).map fun r ↦
    let next := advanceTurn s r
    if cornerInHalfPlane next.2 ∧ next.2 ∉ used then
      prunedContourCount k next (next.2 :: used)
    else 0).sum

private theorem length_prunedContourWords (k : ℕ) (s : GridTurnState) (used : List (ℤ × ℤ)) :
    (prunedContourWords k s used).length = prunedContourCount k s used := by
  induction k generalizing s used with
  | zero => simp only [prunedContourWords, prunedContourCount]; split <;> rfl
  | succ k ih =>
    simp only [prunedContourWords, prunedContourCount, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro r _
    split <;> simp [ih]

private def newCorners (s : GridTurnState) (word : List (Fin 3)) : List (ℤ × ℤ) :=
  ((word.scanl advanceTurn s).map Prod.snd).tail

private theorem newCorners_cons (s : GridTurnState) (r : Fin 3) (word : List (Fin 3)) :
    newCorners s (r :: word) = (advanceTurn s r).2 :: newCorners (advanceTurn s r) word := by
  simp only [newCorners, List.scanl_cons, List.map_cons, List.tail_cons]
  let points := (word.scanl advanceTurn (advanceTurn s r)).map Prod.snd
  have hNe : points ≠ [] := fun he ↦ List.scanl_ne_nil (List.map_eq_nil_iff.mp he)
  have hFirst := List.cons_head_tail hNe
  have hHead : points.head hNe = (advanceTurn s r).2 := by
    simp only [points, List.head_map, List.head_scanl]
  rw [hHead] at hFirst
  exact hFirst.symm

private theorem mem_prunedContourWords {k : ℕ} {s : GridTurnState}
    {used : List (ℤ × ℤ)} (hUsed : used.Nodup) {word : List (Fin 3)} :
    word ∈ prunedContourWords k s used ↔ word.length = k ∧
      (word.foldl advanceTurn s).2 = (0, 1) ∧
      (newCorners s word ++ used).Nodup ∧ ∀ p ∈ newCorners s word, cornerInHalfPlane p := by
  induction word generalizing k s used with
  | nil =>
    cases k with
    | zero => simp [prunedContourWords, newCorners, hUsed]
    | succ k =>
      rw [prunedContourWords]
      constructor
      · intro h
        obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
        dsimp only at hr
        split at hr <;> simp at hr
      · simp
  | cons r word ih =>
    cases k with
    | zero =>
      simp only [List.length_cons, Nat.add_one_ne_zero, false_and, iff_false, prunedContourWords]
      split <;> simp
    | succ k =>
      let next := advanceTurn s r
      have hMem : r :: word ∈ prunedContourWords (k + 1) s used ↔
          (cornerInHalfPlane next.2 ∧ next.2 ∉ used) ∧ word ∈ prunedContourWords k next (next.2 :: used) := by
        rw [prunedContourWords]
        constructor
        · intro h
          obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
          dsimp only at ha
          split at ha
          · rename_i hStep
            obtain ⟨w, hw, hEq⟩ := List.mem_map.mp ha
            obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
            exact ⟨hStep, hw⟩
          · simp at ha
        · rintro ⟨hStep, hw⟩
          refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩
          dsimp only
          rw [ite_eq_left hStep]
          exact List.mem_map.mpr ⟨word, hw, rfl⟩
      have hp : (next.2 :: (newCorners next word ++ used)).Nodup ↔
          (newCorners next word ++ next.2 :: used).Nodup := List.perm_middle.nodup_iff.symm
      rw [hMem, newCorners_cons, List.cons_append]
      dsimp only [next] at hp
      rw [hp]
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      change ((cornerInHalfPlane next.2 ∧ next.2 ∉ used) ∧
          word ∈ prunedContourWords k next (next.2 :: used)) ↔
        word.length = k ∧ (word.foldl advanceTurn next).2 = (0, 1) ∧
          (newCorners next word ++ next.2 :: used).Nodup ∧
          cornerInHalfPlane next.2 ∧ ∀ p ∈ newCorners next word, cornerInHalfPlane p
      constructor
      · rintro ⟨⟨he, hn⟩, hm⟩
        obtain ⟨hLen, hFinal, hUnique, hSide⟩ := (ih (List.nodup_cons.mpr ⟨hn, hUsed⟩)).mp hm
        exact ⟨hLen, hFinal, hUnique, he, hSide⟩
      · rintro ⟨hLen, hFinal, hUnique, he, hSide⟩
        have hNext := (List.nodup_append.mp hUnique).2.1
        exact ⟨⟨he, (List.nodup_cons.mp hNext).1⟩, (ih hNext).mpr ⟨hLen, hFinal, hUnique, hSide⟩⟩

private theorem prunedContourWords_nodup (k : ℕ) (s : GridTurnState) (used : List (ℤ × ℤ)) :
    (prunedContourWords k s used).Nodup := by
  induction k generalizing s used with
  | zero => simp only [prunedContourWords]; split <;> simp
  | succ k ih =>
    rw [prunedContourWords, List.nodup_flatMap]
    constructor
    · intro r _
      dsimp only
      split
      · exact (ih _ _).map List.cons_injective
      · simp
    · apply (List.nodup_finRange 3).imp
      intro a b hab
      apply List.disjoint_left.mpr
      intro w hwa hwb
      dsimp only at hwa hwb
      split at hwa
      · split at hwb
        · obtain ⟨wa, _, h1⟩ := List.mem_map.mp hwa
          obtain ⟨wb, _, h2⟩ := List.mem_map.mp hwb
          exact hab (List.cons.inj (h1.trans h2.symm)).1
        · simp at hwb
      · simp at hwa

private theorem polygonVertices_state_scan {k : ℕ} (w : Fin k → Fin 3) :
    polygonVertices w = (1, 0) :: (newCorners (0, (1, 0)) (List.ofFn w) ++
      [((List.ofFn w).foldl advanceTurn (0, (1, 0))).2 + step 3]) := by
  unfold polygonVertices polygonDirections
  change ((((List.ofFn w).scanl turn 0) ++ [3]).scanl (fun p d ↦ p + step d) 0).tail = _
  rw [List.scanl_append, List.tail_append_of_ne_nil List.scanl_ne_nil, List.scanl_singleton,
    List.tail_cons, scanl_turn_points, foldl_turn_scanl, zero_add]
  have hE : step 0 = (1, 0) := by decide +kernel
  rw [hE]
  let points := ((List.ofFn w).scanl advanceTurn (0, (1, 0))).map Prod.snd
  change points ++ [_] = (1, 0) :: (points.tail ++ [_])
  have hFirst : (1, 0) :: points.tail = points := by
    have hn : points ≠ [] := by
      intro h
      exact List.scanl_ne_nil (List.map_eq_nil_iff.mp h)
    have hHead := List.cons_head_tail hn
    have hs : points.head hn = (1, 0) := by
      simp only [points, List.head_map, List.head_scanl]
    rwa [hs] at hHead
  rw [← List.cons_append, hFirst]

private theorem polygon_iff_pruned {k : ℕ} (w : Fin k → Fin 3) :
    isPolygon w ↔ List.ofFn w ∈ prunedContourWords k (0, (1, 0)) [(1, 0), (0, 0)] := by
  rw [mem_prunedContourWords (by decide +kernel)]
  simp only [List.length_ofFn, true_and]
  unfold isPolygon
  simp only [polygonVertices_state_scan]
  let p := ((List.ofFn w).foldl advanceTurn (0, (1, 0))).2
  let cs := newCorners (0, (1, 0)) (List.ofFn w)
  change (((1, 0) :: (cs ++ [p + step 3])).getLast? = some (0, 0) ∧
      ((1, 0) :: (cs ++ [p + step 3])).Nodup ∧
      (∀ v ∈ (1, 0) :: (cs ++ [p + step 3]), cornerInHalfPlane v)) ↔
      p = (0, 1) ∧ (cs ++ [(1, 0), (0, 0)]).Nodup ∧
        ∀ v ∈ cs, cornerInHalfPlane v
  have hClose : ((1, 0) :: (cs ++ [p + step 3])).getLast? = some (0, 0) ↔ p = (0, 1) := by
    rw [← List.cons_append]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq]
    change p + step 3 = (0 : ℤ × ℤ) ↔ p = (0, 1)
    rw [← eq_neg_iff_add_eq_zero]
    rfl
  rw [hClose]
  apply and_congr_right
  intro hp
  have hz : p + step 3 = (0, 0) := by rw [hp]; rfl
  rw [hz]
  have hN : ((1, 0) :: (cs ++ [(0, 0)])).Nodup ↔ (cs ++ [(1, 0), (0, 0)]).Nodup :=
    List.perm_middle.nodup_iff.symm
  rw [hN]
  have h0 : cornerInHalfPlane ((0, 0) : ℤ × ℤ) := by decide +kernel
  have h1 : cornerInHalfPlane ((1, 0) : ℤ × ℤ) := by decide +kernel
  apply and_congr_right
  intro _
  constructor
  · intro h v hv
    exact h v (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hv))))
  · intro h v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h1
    rcases List.mem_append.mp hv with hv | hv
    · exact h v hv
    · obtain rfl := List.mem_singleton.mp hv
      exact h0

/-- The pruned traversal counts exactly the canonical polygons used by
the weighted contour series. -/
theorem elementaryPolygonCount_eq_pruned (n : ℕ) :
    elementaryPolygonCount n = prunedContourCount (2 * n + 2) (0, (1, 0)) [(1, 0), (0, 0)] := by
  classical
  let words := prunedContourWords (2 * n + 2) (0, (1, 0)) [(1, 0), (0, 0)]
  rw [← length_prunedContourWords, ← List.toFinset_card_of_nodup (prunedContourWords_nodup _ _ _)]
  unfold elementaryPolygonCount
  rw [← Finset.card_image_of_injective _ List.ofFn_injective]
  apply congrArg Finset.card
  ext ts
  rw [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (polygon_iff_pruned w).mp (Finset.mem_filter.mp hw).2
  · intro h
    change ts ∈ words at h
    have ht := ((mem_prunedContourWords (by decide +kernel)).mp h).1
    let w : Fin (2 * n + 2) → Fin 3 := fun i ↦ ts.get (i.cast ht.symm)
    have hWord : List.ofFn w = ts := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using ht.symm
      · intro i hi hts
        simp only [List.getElem_ofFn, w]
        rfl
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (polygon_iff_pruned w).mpr (hWord ▸ h)⟩,
      hWord⟩

end PEPSProofs.ReadoutBorn
