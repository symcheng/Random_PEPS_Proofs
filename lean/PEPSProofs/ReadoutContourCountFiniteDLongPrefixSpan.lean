import PEPSProofs.ReadoutContourCountFiniteDLongRootings

/-! Perimeter controls the dimensions of the tight bounding rectangle.
The proof applies directly to the canonical contour words, so a
finite transfer can work box by box. -/

namespace PEPSProofs.ReadoutBorn

private def positiveSteps (steps : List ℤ) : ℕ :=
  (steps.filter fun d ↦ decide (d = 1)).length

private theorem positiveSteps_mono {a b : List ℤ} (h : a.Sublist b) :
    positiveSteps a ≤ positiveSteps b :=
  (h.filter (fun d ↦ decide (d = 1))).length_le

private theorem sum_le_positiveSteps (steps : List ℤ) (hBound : ∀ a ∈ steps, a ≤ 1) :
    steps.sum ≤ (positiveSteps steps : ℤ) := by
  induction steps with
  | nil => rfl
  | cons a steps ih =>
    have ha := hBound a (List.mem_cons_self)
    have hTail := ih (fun b hb ↦ hBound b (List.mem_cons_of_mem _ hb))
    by_cases he : a = 1
    · simp [positiveSteps, he] at hTail ⊢
      omega
    · simp [positiveSteps, he] at hTail ⊢
      omega

private theorem sum_prefix_of_mem_scanl {steps : List ℤ} {x : ℤ}
    (h : x ∈ steps.scanl (· + ·) 0) : ∃ p : List ℤ, p <+: steps ∧ p.sum = x := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_scanl, ← List.sum_eq_foldl] at he
  exact ⟨steps.take i, List.take_prefix _ _, he⟩

/-- A coordinate excursion on a closed walk uses no more positive
steps than the entire walk. In the later-to-earlier case the
excursion runs through the identified endpoints. -/
theorem closedUnitWalk_coordinate_spread {steps : List ℤ} (hClosed : steps.sum = 0)
    (hSteps : ∀ a ∈ steps, a ≤ 1) {x y : ℤ}
    (hx : x ∈ steps.scanl (· + ·) 0) (hy : y ∈ steps.scanl (· + ·) 0) :
    y - x ≤ (positiveSteps steps : ℤ) := by
  obtain ⟨pre, hPre, hX⟩ := sum_prefix_of_mem_scanl hx
  obtain ⟨post, hPost, hY⟩ := sum_prefix_of_mem_scanl hy
  by_cases hOrder : pre.length ≤ post.length
  · obtain ⟨middle, hMid⟩ := List.prefix_of_prefix_length_le hPre hPost hOrder
    have hSub : middle.Sublist steps := by
      have hLocal : middle.Sublist (pre ++ middle) := List.sublist_append_right _ _
      rw [hMid] at hLocal
      exact hLocal.trans hPost.sublist
    have hBudget := positiveSteps_mono hSub
    have hControl := sum_le_positiveSteps middle (fun a ha ↦ hSteps a (hSub.subset ha))
    rw [← hMid, List.sum_append] at hY
    omega
  · obtain ⟨middle, hMid⟩ := List.prefix_of_prefix_length_le hPost hPre (by omega)
    obtain ⟨tail, hEnd⟩ := hPre
    have hSub : (post ++ tail).Sublist steps := by
      rw [← hEnd, ← hMid, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)
    have hBudget := positiveSteps_mono hSub
    have hControl := sum_le_positiveSteps (post ++ tail) (fun a ha ↦ hSteps a (hSub.subset ha))
    rw [List.sum_append] at hControl
    rw [← hEnd, List.sum_append, ← hMid, List.sum_append] at hClosed
    rw [← hMid, List.sum_append] at hX
    omega

private def axisCoord (vertical : Bool) (p : ℤ × ℤ) : ℤ :=
  if vertical then p.2 else p.1

private def axisSteps (vertical : Bool) (dirs : List (Fin 4)) : List ℤ :=
  dirs.map fun d ↦ axisCoord vertical (step d)

private theorem axisCoord_add (b : Bool) (p q : ℤ × ℤ) :
    axisCoord b (p + q) = axisCoord b p + axisCoord b q := by
  cases b <;> rfl

private theorem axisCoord_zero (b : Bool) : axisCoord b 0 = 0 := by
  cases b <;> rfl

private theorem axis_scan (b : Bool) (dirs : List (Fin 4)) (start : ℤ × ℤ) :
    (dirs.scanl (fun p d ↦ p + step d) start).map (axisCoord b) =
      (axisSteps b dirs).scanl (· + ·) (axisCoord b start) := by
  induction dirs generalizing start with
  | nil => simp [axisSteps]
  | cons d ds ih =>
    simp only [List.scanl_cons, List.map_cons, axisSteps, List.cons.injEq, true_and]
    rw [← axisCoord_add]
    exact ih _

private theorem axisSteps_closed {k : ℕ} {w : Fin k → Fin 3} (hw : isPolygon w) (b : Bool) :
    (axisSteps b (polygonDirections w)).sum = 0 := by
  have hEnd : (polygonDirections w).foldl (fun p d ↦ p + step d) 0 = 0 := by
    rw [polygonDirections, List.foldl_append, polygonCorners_foldl hw]
    decide +kernel
  have h := congrArg List.getLast? (axis_scan b (polygonDirections w) 0)
  simp only [List.getLast?_map, List.getLast?_scanl, hEnd, Option.map_some, Option.some.injEq,
    axisCoord_zero, ← List.sum_eq_foldl] at h
  exact h.symm

private theorem axis_mem_scan {k : ℕ} {w : Fin k → Fin 3} (b : Bool) {p : ℤ × ℤ}
    (hp : p ∈ polygonCorners w) :
    axisCoord b p ∈ (axisSteps b (polygonDirections w)).scanl (· + ·) 0 := by
  rw [← axisCoord_zero b, ← axis_scan]
  apply List.mem_map.mpr
  refine ⟨p, ?_, rfl⟩
  rw [polygonDirections, List.scanl_append]
  exact List.mem_append.mpr (Or.inl (show p ∈ polygonCorners w from hp))

private theorem axisSteps_unit_le (b : Bool) (dirs : List (Fin 4)) :
    ∀ a ∈ axisSteps b dirs, a ≤ 1 := by
  intro a ha
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
  cases b <;> fin_cases d <;> decide +kernel

private theorem sum_positive_axes (dirs : List (Fin 4)) :
    2 * ((positiveSteps (axisSteps false dirs) : ℤ) + positiveSteps (axisSteps true dirs)) =
      (dirs.length : ℤ) + (axisSteps false dirs).sum + (axisSteps true dirs).sum := by
  induction dirs with
  | nil => rfl
  | cons d tail ih =>
    dsimp only [positiveSteps, axisSteps] at ih ⊢
    fin_cases d <;>
      simp [axisCoord, step] at ih ⊢ <;>
      omega

/-- The sum of the horizontal and vertical spans of a canonical
polygon is at most half its perimeter. The four vertices can be
chosen as the respective coordinate extrema. -/
theorem polygon_rectangle_spans_le {n : ℕ} {w : Fin (2 * n + 2) → Fin 3} (hw : isPolygon w)
    {left right bottom top : ℤ × ℤ}
    (hl : left ∈ polygonCorners w) (hr : right ∈ polygonCorners w)
    (hb : bottom ∈ polygonCorners w) (ht : top ∈ polygonCorners w) :
    (right.1 - left.1) + (top.2 - bottom.2) ≤ (n : ℤ) + 2 := by
  let dirs := polygonDirections w
  have hHorizontal := closedUnitWalk_coordinate_spread (axisSteps_closed hw false)
    (axisSteps_unit_le false dirs) (axis_mem_scan false hl) (axis_mem_scan false hr)
  have hVertical := closedUnitWalk_coordinate_spread (axisSteps_closed hw true)
    (axisSteps_unit_le true dirs) (axis_mem_scan true hb) (axis_mem_scan true ht)
  have hCount := sum_positive_axes dirs
  rw [axisSteps_closed hw false, axisSteps_closed hw true] at hCount
  have hLength : dirs.length = 2 * n + 4 := by
    simp only [dirs, polygonDirections, List.length_append, List.length_scanl, List.length_ofFn,
      List.length_cons, List.length_nil]
  rw [hLength] at hCount
  change right.1 - left.1 ≤ (positiveSteps (axisSteps false dirs) : ℤ) at hHorizontal
  change top.2 - bottom.2 ≤ (positiveSteps (axisSteps true dirs) : ℤ) at hVertical
  omega

end PEPSProofs.ReadoutBorn
