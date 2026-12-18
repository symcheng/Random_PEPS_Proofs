import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripMatching

/-! The path matching transfer is independent of the choice of edge
labels. This transports contour-order labels to grid-scan addresses. -/

namespace PEPSProofs.ReadoutBorn.Strip

/-- Apply the same edge relabeling to both endpoints of every open path. -/
def relabelPaths (f : ℕ → ℕ) (paths : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  paths.map fun (a, b) => (f a, f b)

@[simp] theorem exposed_relabelPaths (f : ℕ → ℕ) (paths : List (ℕ × ℕ)) :
    exposed (relabelPaths f paths) = (exposed paths).map f := by
  induction paths with
  | nil => rfl
  | cons p paths ih =>
    obtain ⟨a, b⟩ := p
    change f a :: f b :: exposed (relabelPaths f paths) = f a :: f b :: (exposed paths).map f
    rw [ih]

theorem takePort_relabelPaths {f : ℕ → ℕ} (hf : Function.Injective f)
    (a : ℕ) (paths : List (ℕ × ℕ)) :
    takePort (f a) (relabelPaths f paths) =
      (takePort a paths).map fun (mate, rest) => (f mate, relabelPaths f rest) := by
  induction paths with
  | nil => rfl
  | cons p paths ih =>
    obtain ⟨b, c⟩ := p
    rw [show relabelPaths f ((b, c) :: paths) = (f b, f c) :: relabelPaths f paths from rfl,
      takePort, takePort]
    by_cases hb : a = b
    · subst b
      simp
    · have hb' : f a ≠ f b := fun h => hb (hf h)
      rw [ite_eq_right hb, ite_eq_right hb']
      by_cases hc : a = c
      · subst c
        simp
      · have hc' : f a ≠ f c := fun h => hc (hf h)
        rw [ite_eq_right hc, ite_eq_right hc', ih]
        cases takePort a paths with
        | none => rfl
        | some result => obtain ⟨d, rest⟩ := result; rfl

/-- Relabel the exposed legs of a scan state. -/
def State.relabel (f : ℕ → ℕ) : State → State
  | .pending paths => .pending (relabelPaths f paths)
  | .closed => .closed

/-- Relabel the inputs and outputs at a scanned vertex. -/
def Move.relabel (f : ℕ → ℕ) : Move → Move
  | .blank => .blank
  | .beginPath a b => .beginPath (f a) (f b)
  | .extendPath a b => .extendPath (f a) (f b)
  | .joinPaths a b => .joinPaths (f a) (f b)

private theorem mem_exposed_relabel {f : ℕ → ℕ} (hf : Function.Injective f)
    (a : ℕ) (paths : List (ℕ × ℕ)) : f a ∈ exposed (relabelPaths f paths) ↔ a ∈ exposed paths := by
  rw [exposed_relabelPaths, List.mem_map]
  exact ⟨fun ⟨b, hb, he⟩ => hf he ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

/-- An injective change of edge labels leaves the status and all local
matching outcomes unchanged. -/
theorem advance_relabel {f : ℕ → ℕ} (hf : Function.Injective f) (state : State) (move : Move) :
    advance (state.relabel f) (move.relabel f) = (advance state move).map (State.relabel f) := by
  cases state with
  | closed => cases move <;> rfl
  | pending paths =>
    cases move with
    | blank => rfl
    | beginPath a b =>
      have hEq : f a ≠ f b ↔ a ≠ b := not_congr hf.eq_iff
      simp only [State.relabel, Move.relabel, advance, hEq, mem_exposed_relabel hf]
      split <;> rfl
    | extendPath a b =>
      simp only [State.relabel, Move.relabel, advance, mem_exposed_relabel hf, takePort_relabelPaths hf]
      split
      · rfl
      · cases takePort a paths with
        | none => rfl
        | some result => obtain ⟨mate, rest⟩ := result; rfl
    | joinPaths a b =>
      simp only [State.relabel, Move.relabel, advance, takePort_relabelPaths hf]
      cases takePort a paths with
      | none => rfl
      | some result =>
        obtain ⟨other, rest⟩ := result
        simp only [Option.map_some, hf.eq_iff, relabelPaths, List.isEmpty_map]
        split
        · split <;> rfl
        · rw [← relabelPaths, takePort_relabelPaths hf]
          cases takePort b rest with
          | none => rfl
          | some result => obtain ⟨mate, untouched⟩ := result; rfl

/-- Relabeling the whole contour scan preserves its success or failure. -/
theorem scan_relabel {f : ℕ → ℕ} (hf : Function.Injective f) (state : State) (moves : List Move) :
    scan (state.relabel f) (moves.map (Move.relabel f)) = (scan state moves).map (State.relabel f) := by
  induction moves generalizing state with
  | nil => rfl
  | cons move moves ih =>
    rw [List.map_cons, scan, scan, advance_relabel hf]
    cases advance state move with
    | none => rfl
    | some next => exact ih next

end PEPSProofs.ReadoutBorn.Strip
