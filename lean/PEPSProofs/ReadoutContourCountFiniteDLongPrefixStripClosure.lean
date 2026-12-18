import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripMatching

/-! Characterize the single closing vertex of a successful strip scan. -/

namespace PEPSProofs.ReadoutBorn.Strip

/-- Splitting the scan at a row or vertex boundary preserves its effect. -/
theorem scan_append (state : State) (before after : List Move) :
    scan state (before ++ after) = (scan state before).bind (fun next => scan next after) := by
  induction before generalizing state with
  | nil => rfl
  | cons move moves ih =>
    rw [List.cons_append, scan, scan]
    cases advance state move <;> simp [ih]

/-- From an open state, a transition to the closed state can only join
the two endpoints of the one remaining path. -/
theorem advance_pending_closed_iff {paths : List (ℕ × ℕ)} {move : Move} :
    advance (.pending paths) move = some .closed ↔ ∃ a b, move = .joinPaths a b ∧
      (paths = [(a, b)] ∨ paths = [(b, a)]) := by
  cases move with
  | blank => simp [advance]
  | beginPath a b =>
    simp only [reduceCtorEq, false_and, exists_const, iff_false]
    rw [advance]
    split <;> simp
  | extendPath a b =>
    simp only [reduceCtorEq, false_and, exists_const, iff_false]
    rw [advance]
    split
    · simp
    · cases takePort a paths <;> simp
  | joinPaths a b =>
    rw [advance_join_closed_iff]
    constructor
    · exact fun h => ⟨a, b, rfl, h⟩
    · rintro ⟨x, y, h, hp⟩
      cases h
      exact hp

/-- A scan completes one contour if there is a prefix ending in a
single path, its two exposed labels join at the closing vertex, and all
later vertices select no contour edges. -/
theorem scan_pending_closed_iff (start : List (ℕ × ℕ)) (moves : List Move) :
    scan (.pending start) moves = some .closed ↔
      ∃ (before after : List Move) (a b : ℕ) (paths : List (ℕ × ℕ)),
        moves = before ++ .joinPaths a b :: after ∧
        scan (.pending start) before = some (.pending paths) ∧
        (paths = [(a, b)] ∨ paths = [(b, a)]) ∧
        ∀ move ∈ after, move = .blank := by
  constructor
  · intro hScan
    induction moves generalizing start with
    | nil => simp [scan] at hScan
    | cons move tail ih =>
      rw [scan] at hScan
      cases hStep : advance (.pending start) move with
      | none => simp [hStep] at hScan
      | some state =>
        have hTail : scan state tail = some .closed := by simpa [hStep] using hScan
        cases state with
        | pending next =>
          obtain ⟨before, after, a, b, paths, rfl, hBefore, hOne, hBlank⟩ := ih next hTail
          exact ⟨move :: before, after, a, b, paths, rfl, by simpa [scan, hStep] using hBefore,
            hOne, hBlank⟩
        | closed =>
          obtain ⟨a, b, rfl, hOne⟩ := advance_pending_closed_iff.mp hStep
          exact ⟨[], tail, a, b, start, rfl, rfl, hOne, (scan_from_closed_iff tail).mp hTail⟩
  · rintro ⟨before, after, a, b, paths, rfl, hBefore, hOne, hBlank⟩
    rw [scan_append, hBefore]
    change scan (.pending paths) (.joinPaths a b :: after) = some .closed
    rw [scan, (advance_join_closed_iff paths a b).mpr hOne]
    exact (scan_from_closed_iff after).mpr hBlank

end PEPSProofs.ReadoutBorn.Strip
