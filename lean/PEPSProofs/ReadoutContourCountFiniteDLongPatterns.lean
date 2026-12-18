import PEPSProofs.ReadoutContourCountFiniteDCompletion

/-! Return patterns can be excluded by a finite-memory contour checker.
The rejection rule follows from the actual polygon word definition. -/

namespace PEPSProofs.ReadoutBorn

def rotateGridPoint (heading : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  if heading = 0 then p else if heading = 1 then (-p.2, p.1)
  else if heading = 2 then -p else (p.2, -p.1)

private theorem rotateGridPoint_add (h : Fin 4) (x y : ℤ × ℤ) :
    rotateGridPoint h (x + y) = rotateGridPoint h x + rotateGridPoint h y := by
  fin_cases h <;> simp [rotateGridPoint, Prod.add_def, add_comm]

theorem rotateGridPoint_zero (h : Fin 4) : rotateGridPoint h 0 = 0 := by
  fin_cases h <;> decide +kernel

private theorem step_add_heading (h d : Fin 4) : step (h + d) = rotateGridPoint h (step d) := by
  have he : ∀ h d : Fin 4, step (h + d) = rotateGridPoint h (step d) := by decide +kernel
  exact he h d

private theorem turn_add_heading (h d : Fin 4) (r : Fin 3) : turn (h + d) r = h + turn d r := by
  have he : ∀ (h d : Fin 4) (r : Fin 3), turn (h + d) r = h + turn d r := by decide +kernel
  exact he h d r

theorem advanceTurn_change_origin_heading (word : List (Fin 3)) (h d : Fin 4) (o p : ℤ × ℤ) :
    word.foldl advanceTurn (h + d, o + rotateGridPoint h p) =
      (h + (word.foldl advanceTurn (d, p)).1, o + rotateGridPoint h (word.foldl advanceTurn (d, p)).2) := by
  induction word generalizing d p with
  | nil => rfl
  | cons r ts ih =>
    simp only [List.foldl_cons, advanceTurn, turn_add_heading, step_add_heading]
    rw [add_assoc, ← rotateGridPoint_add]
    exact ih (turn d r) (p + step (turn d r))

/-- After a return subword the walk reaches the same point independently
of its entering heading and absolute starting point. -/
theorem advanceTurn_returns_of_zero_displacement (word : List (Fin 3))
    (hZero : completionDisplacement 0 word = 0) (head : Fin 4) (pos : ℤ × ℤ) :
    (word.foldl advanceTurn (head, pos)).2 = pos := by
  have h := congrArg Prod.snd (advanceTurn_change_origin_heading word head 0 pos 0)
  simp only [add_zero, rotateGridPoint_zero] at h
  change _ = pos + rotateGridPoint head (completionDisplacement 0 word) at h
  simpa only [hZero, rotateGridPoint_zero, add_zero] using h

/-- Relative-turn scanning gives the same vertices after the first edge. -/
theorem scanl_turn_points (word : List (Fin 3)) (head : Fin 4) (pos : ℤ × ℤ) :
    ((word.scanl turn head).scanl (fun a d ↦ a + step d) pos).tail =
      (word.scanl advanceTurn (head, pos + step head)).map Prod.snd := by
  induction word generalizing head pos with
  | nil => simp
  | cons r word ih =>
    simp only [List.scanl_cons, List.tail_cons, advanceTurn, List.map_cons, ← ih]
    cases word.scanl turn (turn head r) <;> simp

private theorem interior_scan_nodup {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w) :
    ((List.ofFn w).scanl advanceTurn (0, step 0) |>.map Prod.snd).Nodup := by
  rw [← zero_add (step 0), ← scanl_turn_points]
  have h := hw.2.1
  unfold polygonVertices polygonDirections at h
  change (((List.ofFn w).scanl turn 0 ++ [3]).scanl (fun p d ↦ p + step d) 0).tail.Nodup at h
  have hSub : List.Sublist ((List.ofFn w).scanl turn 0 |>.scanl (fun p d ↦ p + step d) 0).tail
      (((List.ofFn w).scanl turn 0 ++ [3]).scanl (fun p d ↦ p + step d) 0).tail := by
    rw [List.scanl_append]
    exact (List.sublist_append_left _ _).tail
  exact h.sublist hSub

/-- A nonempty return factor violates simplicity for any initial heading. -/
private theorem turn_word_excludes_return_factor {walk : List (Fin 3)} {init : Fin 4 × (ℤ × ℤ)}
    (hN : ((walk.scanl advanceTurn init).map Prod.snd).Nodup)
    {word : List (Fin 3)} (hn : word ≠ []) (hZero : completionDisplacement 0 word = 0) :
    ¬ word.IsInfix walk := by
  rintro ⟨pre, post, hInfix⟩
  let before := pre.foldl advanceTurn init
  rw [← hInfix, List.scanl_append] at hN
  change (((pre ++ word).scanl advanceTurn init ++
    (post.scanl advanceTurn ((pre ++ word).foldl advanceTurn init)).tail).map Prod.snd).Nodup at hN
  rw [List.map_append] at hN
  have hN' := (List.nodup_append.mp hN).1
  rw [List.scanl_append, List.map_append] at hN'
  have hDisjoint := (List.nodup_append.mp hN').2.2
  have hLeft : before.2 ∈ (pre.scanl advanceTurn init).map Prod.snd := by
    apply List.mem_map.mpr
    exact ⟨before, List.mem_of_getLast? List.getLast?_scanl, rfl⟩
  let after := word.foldl advanceTurn before
  have hReturn : after.2 = before.2 := advanceTurn_returns_of_zero_displacement word hZero before.1 before.2
  have hLast : ((word.scanl advanceTurn before).tail).getLast? = some after := by
    rw [List.getLast?_tail, List.length_scanl, ite_eq_right (by simpa using hn), List.getLast?_scanl]
  have hRight : before.2 ∈ ((word.scanl advanceTurn before).tail).map Prod.snd :=
    List.mem_map.mpr ⟨after, List.mem_of_getLast? hLast, hReturn⟩
  exact hDisjoint _ hLeft _ hRight rfl

/-- Every nonempty witnessed return factor would repeat a vertex of
a simple lattice traversal. -/
theorem simple_walk_word_excludes_return_factor {walk : List (Fin 3)} {heading : Fin 4}
    {origin : ℤ × ℤ}
    (hN : ((walk.scanl turn heading).scanl (fun p d ↦ p + step d) origin).Nodup)
    {word : List (Fin 3)} (hn : word ≠ []) (hZero : completionDisplacement 0 word = 0) :
    ¬ word.IsInfix walk := by
  apply turn_word_excludes_return_factor (init := (heading, origin + step heading)) _ hn hZero
  rw [← scanl_turn_points]
  exact hN.tail

/-- A nonempty return word cannot occur as a contiguous factor of any
admitted contour. This is the sound rejection rule for local-memory checks. -/
theorem polygon_word_excludes_return_factor {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w)
    {word : List (Fin 3)} (hn : word ≠ []) (hZero : completionDisplacement 0 word = 0) :
    ¬ word.IsInfix (List.ofFn w) :=
  turn_word_excludes_return_factor (interior_scan_nodup hw) hn hZero

end PEPSProofs.ReadoutBorn
