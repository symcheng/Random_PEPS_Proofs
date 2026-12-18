import PEPSProofs.ReadoutContourCountFiniteDLongPrefixGridStrip

/-! The open components along a frontier are paths, each represented by
its two exposed edge labels. The scan distinguishes an empty frontier
before any cycle from a frontier after completing its only cycle. -/

namespace PEPSProofs.ReadoutBorn.Strip

/-- The exposed edge labels of the open paths. -/
def exposed : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a, b) :: paths => a :: b :: exposed paths

/-- Remove the path incident to the given port, returning its other port
and the untouched paths. -/
def takePort (port : ℕ) : List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | [] => none
  | (a, b) :: paths =>
    if port = a then some (b, paths)
    else if port = b then some (a, paths)
    else (takePort port paths).map fun (other, rest) => (other, (a, b) :: rest)

/-- Successful removal consumes exactly the indicated pair of labels. -/
theorem takePort_exposed {port other : ℕ} {paths rest : List (ℕ × ℕ)}
    (h : takePort port paths = some (other, rest)) :
    (exposed paths).Perm (port :: other :: exposed rest) := by
  induction paths generalizing rest with
  | nil => simp [takePort] at h
  | cons pair paths ih =>
    obtain ⟨a, b⟩ := pair
    rw [takePort] at h
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [exposed, he]
      exact List.Perm.refl _
    · split at h
      · rename_i he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [exposed, he]
        exact List.Perm.swap _ _ _
      · cases hTail : takePort port paths with
        | none => simp [hTail] at h
        | some result =>
          obtain ⟨mate, tail⟩ := result
          simp only [hTail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          calc
            (a :: b :: exposed paths).Perm (a :: b :: port :: mate :: exposed tail) :=
              ((ih hTail).cons b).cons a
            List.Perm _ (port :: mate :: a :: b :: exposed tail) :=
              (List.perm_append_comm (l₁ := [a, b]) (l₂ := [port, mate])).append_right _

/-- A missing endpoint is exactly a label absent from the frontier. -/
theorem takePort_eq_none_iff (port : ℕ) (paths : List (ℕ × ℕ)) :
    takePort port paths = none ↔ port ∉ exposed paths := by
  induction paths with
  | nil => simp [takePort, exposed]
  | cons pair paths ih =>
    obtain ⟨a, b⟩ := pair
    by_cases ha : port = a
    · simp [takePort, exposed, ha]
    · by_cases hb : port = b
      · rw [takePort, ite_eq_right ha, ite_eq_left hb]
        simp [exposed, hb]
      · simp [takePort, exposed, ha, hb, ih]

/-- A successful extraction leaves no other paths precisely for a single
pair containing the two given labels. -/
theorem takePort_eq_some_empty_iff (port other : ℕ) (paths : List (ℕ × ℕ)) :
    takePort port paths = some (other, []) ↔ paths = [(port, other)] ∨ paths = [(other, port)] := by
  constructor
  · intro h
    have hLen := (takePort_exposed h).length_eq
    cases paths with
    | nil => simp [takePort] at h
    | cons pair tail =>
      have hTail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons head tail =>
          obtain ⟨a, b⟩ := pair
          obtain ⟨c, d⟩ := head
          simp [exposed] at hLen
      subst tail
      obtain ⟨a, b⟩ := pair
      by_cases ha : port = a
      · simp [takePort, ha] at h
        exact Or.inl (by simp [ha, h])
      · by_cases hb : port = b
        · rw [takePort, ite_eq_right ha, ite_eq_left hb] at h
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
          exact Or.inr (by rw [hb])
        · simp [takePort, ha, hb] at h
  · rintro (rfl | rfl)
    · simp [takePort]
    · by_cases h : port = other
      · simp [takePort, h]
      · simp [takePort, h]

/-- The two states with no exposed ports are distinguished. -/
inductive State where
  | pending (paths : List (ℕ × ℕ))
  | closed
  deriving DecidableEq, Repr

/-- Edge labels crossing the current cut. -/
def State.ports : State → List ℕ
  | .pending paths => exposed paths
  | .closed => []

/-- Each exposed leg belongs to exactly one open path. -/
def State.Valid : State → Prop
  | .pending paths => (exposed paths).Nodup
  | .closed => True

/-- At a grid vertex a selected contour uses either zero or two edges.
These are the four possibilities according to the incoming legs. -/
inductive Move where
  | blank
  | beginPath (first second : ℕ)
  | extendPath (input output : ℕ)
  | joinPaths (first second : ℕ)
  deriving DecidableEq, Repr

/-- The labels consumed at this vertex. -/
def Move.inputs : Move → List ℕ
  | .blank | .beginPath _ _ => []
  | .extendPath a _ => [a]
  | .joinPaths a b => [a, b]

/-- The labels created at this vertex. -/
def Move.outputs : Move → List ℕ
  | .blank | .joinPaths _ _ => []
  | .beginPath a b => [a, b]
  | .extendPath _ b => [b]

/-- Update the open-path matching at one vertex. If two endpoints of the
same path meet, this closes the contour only if no open path remains. -/
def advance : State → Move → Option State
  | state, .blank => some state
  | .closed, _ => none
  | .pending paths, .beginPath a b =>
    if a ≠ b ∧ a ∉ exposed paths ∧ b ∉ exposed paths then some (.pending ((a, b) :: paths))
    else none
  | .pending paths, .extendPath a b =>
    if b ∈ exposed paths then none
    else (takePort a paths).map fun (other, rest) => .pending ((other, b) :: rest)
  | .pending paths, .joinPaths a b =>
    match takePort a paths with
    | none => none
    | some (other, rest) =>
      if other = b then if rest.isEmpty then some .closed else none
      else (takePort b rest).map fun (mate, untouched) => .pending ((other, mate) :: untouched)

/-- Every successful local update preserves distinct frontier labels. -/
theorem advance_valid {current next : State} {move : Move} (hCurrent : current.Valid)
    (hAdvance : advance current move = some next) : next.Valid := by
  cases move with
  | blank =>
    simp only [advance, Option.some.injEq] at hAdvance
    rwa [← hAdvance]
  | beginPath a b =>
    cases current with
    | closed => simp [advance] at hAdvance
    | pending paths =>
      rw [advance] at hAdvance
      split at hAdvance
      · rename_i hFresh
        cases Option.some.inj hAdvance
        simpa [State.Valid, exposed, List.nodup_cons, hFresh.1, hFresh.2.1, hFresh.2.2] using hCurrent
      · simp at hAdvance
  | extendPath a b =>
    cases current with
    | closed => simp [advance] at hAdvance
    | pending paths =>
      rw [advance] at hAdvance
      split at hAdvance
      · simp at hAdvance
      · rename_i hFresh
        cases hTake : takePort a paths with
        | none => simp [hTake] at hAdvance
        | some result =>
          obtain ⟨mate, rest⟩ := result
          simp only [hTake, Option.map_some, Option.some.injEq] at hAdvance
          subst next
          have hPorts := takePort_exposed hTake
          have hRest := (List.nodup_cons.mp (hPorts.nodup_iff.mp hCurrent)).2
          have hFresh' : b ∉ mate :: exposed rest := fun hb => hFresh
            (hPorts.mem_iff.mpr (List.mem_cons_of_mem _ hb))
          change (mate :: b :: exposed rest).Nodup
          exact (List.Perm.swap b mate (exposed rest)).nodup_iff.mpr
            (List.nodup_cons.mpr ⟨hFresh', hRest⟩)
  | joinPaths a b =>
    cases current with
    | closed => simp [advance] at hAdvance
    | pending paths =>
      rw [advance] at hAdvance
      cases hTake : takePort a paths with
      | none => simp [hTake] at hAdvance
      | some result =>
        obtain ⟨other, rest⟩ := result
        simp only [hTake] at hAdvance
        split at hAdvance
        · split at hAdvance
          · cases Option.some.inj hAdvance
            trivial
          · simp at hAdvance
        · cases hTake' : takePort b rest with
          | none => simp [hTake'] at hAdvance
          | some result =>
            obtain ⟨mate, untouched⟩ := result
            simp only [hTake', Option.map_some, Option.some.injEq] at hAdvance
            subst next
            have hPorts := takePort_exposed hTake
            have hPorts' := takePort_exposed hTake'
            have hRemaining := (List.nodup_cons.mp (hPorts.nodup_iff.mp hCurrent)).2
            have hAll := (hPorts'.cons other).nodup_iff.mp hRemaining
            change (other :: mate :: exposed untouched).Nodup
            exact hAll.sublist ((List.Sublist.cons _ (List.Sublist.refl _)).cons_cons other)

/-- The update removes the incoming labels and adds the outgoing labels,
with every other frontier label preserved exactly once. -/
theorem advance_preserves_ports {current next : State} {move : Move}
    (h : advance current move = some next) :
    (move.inputs ++ next.ports).Perm (move.outputs ++ current.ports) := by
  cases move with
  | blank =>
    simp only [advance, Option.some.injEq] at h
    subst next
    exact List.Perm.refl _
  | beginPath a b =>
    cases current with
    | closed => simp [advance] at h
    | pending paths =>
      rw [advance] at h
      split at h
      · cases Option.some.inj h
        exact List.Perm.refl _
      · simp at h
  | extendPath a b =>
    cases current with
    | closed => simp [advance] at h
    | pending paths =>
      rw [advance] at h
      split at h
      · simp at h
      · cases hTake : takePort a paths with
        | none => simp [hTake] at h
        | some found =>
          obtain ⟨other, rest⟩ := found
          simp only [hTake, Option.map_some, Option.some.injEq] at h
          subst next
          change List.Perm (a :: other :: b :: exposed rest) (b :: exposed paths)
          exact (List.perm_middle (a := b) (l₁ := [a, other]) (l₂ := exposed rest)).trans
            ((takePort_exposed hTake).symm.cons b)
  | joinPaths a b =>
    cases current with
    | closed => simp [advance] at h
    | pending paths =>
      rw [advance] at h
      cases hTake : takePort a paths with
      | none => simp [hTake] at h
      | some found =>
        obtain ⟨other, rest⟩ := found
        simp only [hTake] at h
        by_cases he : other = b
        · subst other
          rw [ite_eq_left rfl] at h
          cases rest with
          | nil =>
            cases Option.some.inj h
            exact (takePort_exposed hTake).symm
          | cons pair tail => simp at h
        · rw [ite_eq_right he] at h
          cases hTake' : takePort b rest with
          | none => simp [hTake'] at h
          | some found =>
            obtain ⟨mate, remaining⟩ := found
            simp only [hTake', Option.map_some, Option.some.injEq] at h
            subst next
            change List.Perm (a :: b :: other :: mate :: exposed remaining) (exposed paths)
            exact ((List.Perm.swap other b _).cons a).trans
              ((((takePort_exposed hTake').symm.cons other).cons a).trans (takePort_exposed hTake).symm)

/-- Joining ports closes a pending frontier exactly when there is a
single path and its endpoints are the two joining ports. -/
theorem advance_join_closed_iff (paths : List (ℕ × ℕ)) (a b : ℕ) :
    advance (.pending paths) (.joinPaths a b) = some .closed ↔
      paths = [(a, b)] ∨ paths = [(b, a)] := by
  rw [← takePort_eq_some_empty_iff, advance]
  cases hTake : takePort a paths with
  | none => simp
  | some result =>
    obtain ⟨other, rest⟩ := result
    by_cases he : other = b
    · subst other
      cases rest <;> simp
    · cases takePort b rest <;> simp [he]

/-- After closing a contour, only vertices with no selected edges can
be scanned successfully. -/
theorem advance_from_closed_iff (move : Move) (next : State) :
    advance .closed move = some next ↔ move = .blank ∧ next = .closed := by
  cases move <;> cases next <;> simp [advance]

/-- Scan a prescribed sequence of local degree-zero or degree-two moves. -/
def scan (state : State) : List Move → Option State
  | [] => some state
  | move :: moves => (advance state move).bind fun next => scan next moves

theorem scan_valid {state result : State} {moves : List Move} (hs : state.Valid)
    (hScan : scan state moves = some result) : result.Valid := by
  induction moves generalizing state with
  | nil =>
    simp only [scan, Option.some.injEq] at hScan
    rwa [← hScan]
  | cons move moves ih =>
    rw [scan] at hScan
    cases hNext : advance state move with
    | none => simp [hNext] at hScan
    | some next =>
      rw [hNext] at hScan
      exact ih (advance_valid hs hNext) hScan

/-- A successfully completed contour can only be followed by blank
vertices, ruling out a second loop. -/
theorem scan_from_closed_iff (moves : List Move) :
    scan .closed moves = some .closed ↔ ∀ move ∈ moves, move = .blank := by
  induction moves with
  | nil => simp [scan]
  | cons move moves ih => cases move <;> simp [scan, advance, ih]

end PEPSProofs.ReadoutBorn.Strip
