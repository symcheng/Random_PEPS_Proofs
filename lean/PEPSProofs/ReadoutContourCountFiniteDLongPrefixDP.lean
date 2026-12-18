import PEPSProofs.ReadoutContourCountFiniteDLongPrefixStripMatching
import Mathlib.Data.List.Sort
import Std.Data.HashMap

/-! Scan a rectangular square-lattice box in row-major order. Count a
polygon once, in its tight box, and only when exactly one cycle closes. -/

namespace PEPSProofs.ReadoutBorn.Strip

private def orderPair (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

private def pairBefore (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private instance : DecidableRel pairBefore := fun a b =>
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

/-- Cache keys use ordered pairs and a sorted list of pairs. `none`
encodes the closed state, separately from the initial empty matching. -/
def State.key : State → Option (List (ℕ × ℕ))
  | .pending paths => some ((paths.map orderPair).insertionSort pairBefore)
  | .closed => none

/-- Decode either a pending matching or the closed state. -/
def decodeKey : Option (List (ℕ × ℕ)) → State
  | some paths => .pending paths
  | none => .closed

private theorem exposed_flatMap (paths : List (ℕ × ℕ)) :
    exposed paths = paths.flatMap (fun p => [p.1, p.2]) := by
  induction paths with
  | nil => rfl
  | cons p paths ih =>
    obtain ⟨a, b⟩ := p
    simp [exposed, ih]

private theorem exposed_orderPair (paths : List (ℕ × ℕ)) :
    (exposed (paths.map orderPair)).Perm (exposed paths) := by
  induction paths with
  | nil => rfl
  | cons p paths ih =>
    obtain ⟨a, b⟩ := p
    by_cases hab : a ≤ b
    · simp only [List.map_cons, orderPair, min_eq_left hab, max_eq_right hab, exposed]
      exact (ih.cons b).cons a
    · have hba : b ≤ a := by omega
      simp only [List.map_cons, orderPair, min_eq_right hba, max_eq_left hba, exposed]
      exact (List.Perm.swap a b _).trans ((ih.cons b).cons a)

/-- Canonicalizing a key preserves the exact exposed set. -/
theorem decodeKey_ports (state : State) : (decodeKey state.key).ports.Perm state.ports := by
  cases state with
  | closed => rfl
  | pending paths =>
    change (exposed ((paths.map orderPair).insertionSort pairBefore)).Perm (exposed paths)
    apply List.Perm.trans _ (exposed_orderPair paths)
    rw [exposed_flatMap, exposed_flatMap]
    exact (List.perm_insertionSort pairBefore _).flatMap_right _

/-- The normalized key preserves the invariant checked by the local transfer. -/
theorem decodeKey_valid {state : State} (h : state.Valid) : (decodeKey state.key).Valid := by
  cases state with
  | closed => trivial
  | pending paths => exact (decodeKey_ports (.pending paths)).nodup_iff.mpr h

/-- Canonicalizing a path list preserves its unordered endpoint pairs,
so it retains the information needed to tell joining from closing. -/
theorem key_preserves_pairs (paths : List (ℕ × ℕ)) :
    (((paths.map orderPair).insertionSort pairBefore).map fun p => s(p.1, p.2)).Perm
      (paths.map fun p => s(p.1, p.2)) := by
  refine ((List.perm_insertionSort pairBefore _).map _).trans ?_
  rw [List.map_map]
  suffices h : paths.map ((fun p : ℕ × ℕ => s(p.1, p.2)) ∘ orderPair) =
      paths.map (fun p => s(p.1, p.2)) from h ▸ List.Perm.refl _
  apply List.map_congr_left
  intro p _
  obtain ⟨a, b⟩ := p
  by_cases hab : a ≤ b
  · simp [orderPair, min_eq_left hab, max_eq_right hab]
  · have hba : b ≤ a := by omega
    simp [orderPair, min_eq_right hba, max_eq_left hba, Sym2.eq_swap]

/-- Edge labels are indexed by their earlier vertex and direction.
The two available directions use the two parities. -/
def gridMoves (width height index : ℕ) (state : State) : List Move :=
  let stride := width + 1
  let column := index % stride
  let row := index / stride
  let west := 2 * (index - 1)
  let south := 2 * (index - stride) + 1
  let east := 2 * index
  let north := 2 * index + 1
  let hasWest := decide (0 < column ∧ west ∈ state.ports)
  let hasSouth := decide (0 < row ∧ south ∈ state.ports)
  match hasWest, hasSouth with
  | true, true => [.joinPaths west south]
  | true, false =>
    (if column < width then [.extendPath west east] else []) ++
      (if row < height then [.extendPath west north] else [])
  | false, true =>
    (if column < width then [.extendPath south east] else []) ++
      (if row < height then [.extendPath south north] else [])
  | false, false =>
    .blank :: (if column < width ∧ row < height then [.beginPath east north] else [])

private def touchMask (width height index : ℕ) : ℕ :=
  let column := index % (width + 1)
  let row := index / (width + 1)
  (if column = 0 then 1 else 0) + (if column = width then 2 else 0) +
    (if row = 0 then 4 else 0) + (if row = height then 8 else 0)

/-- A transfer key recording the open paths, used edges, and touched sides. -/
structure Entry where
  frontier : Option (List (ℕ × ℕ))
  perimeter : ℕ
  touched : ℕ
  deriving DecidableEq, BEq, Hashable

/-- All possible next keys at one scanned vertex. -/
def stepEntry (width height perimeter index : ℕ) (entry : Entry) : List Entry :=
  let state := decodeKey entry.frontier
  (gridMoves width height index state).filterMap fun move => do
    let next ← advance state move
    let used := entry.perimeter + move.outputs.length
    if perimeter < used then none
    else
      let touched := match move with
        | .blank => entry.touched
        | _ => entry.touched ||| touchMask width height index
      some ⟨next.key, used, touched⟩

private def transfer (width height perimeter index : ℕ) (table : Std.HashMap Entry ℕ) : Std.HashMap Entry ℕ :=
  table.fold (fun result entry ways => (stepEntry width height perimeter index entry).foldl
    (fun acc next => acc.insert next (acc.getD next 0 + ways)) result) ∅

/-- Scan all vertices of a fixed rectangle. The terminal key requires the
requested perimeter, all four sides touched, and one completed cycle. -/
def rectangleCount (width height perimeter : ℕ) : ℕ :=
  let start : Std.HashMap Entry ℕ := (∅ : Std.HashMap Entry ℕ).insert ⟨some [], 0, 0⟩ 1
  let vertices := (width + 1) * (height + 1)
  let finish := (List.range vertices).foldl (fun table i => transfer width height perimeter i table) start
  finish.getD ⟨none, perimeter, 15⟩ 0

private def addWays (key : Entry) (ways : ℕ) : List (Entry × ℕ) → List (Entry × ℕ)
  | [] => [(key, ways)]
  | (old, count) :: rest =>
    if key = old then (old, count + ways) :: rest
    else (old, count) :: addWays key ways rest

/-- Apply one vertex transfer using a transparent table of counts. -/
def transferList (width height perimeter index : ℕ) (table : List (Entry × ℕ)) :
    List (Entry × ℕ) :=
  table.foldl (fun result (entry, ways) => (stepEntry width height perimeter index entry).foldl
    (fun acc next => addWays next ways acc) result) []

/-- The same local recurrence with a transparent association list. This
is the small-box kernel checker, independent of hash-map reduction. -/
def rectangleCountList (width height perimeter : ℕ) : ℕ :=
  let start : List (Entry × ℕ) := [(⟨some [], 0, 0⟩, 1)]
  let vertices := (width + 1) * (height + 1)
  let finish := (List.range vertices).foldl (fun table i => transferList width height perimeter i table) start
  (finish.lookup ⟨none, perimeter, 15⟩).getD 0

private def sumBoxRow (count : ℕ → ℕ → ℕ → ℕ) (perimeter width : ℕ) : ℕ :=
  ((List.range (perimeter / 2 + 1 - 2 * width)).map fun k =>
    let height := width + k
    (if width = height then 1 else 2) * count width height perimeter).sum

/-- Sum the tight boxes by orienting the short side across the strip.
Rectangles with unequal sides give both orientations. -/
private def sumBoxes (count : ℕ → ℕ → ℕ → ℕ) (perimeter : ℕ) : ℕ :=
  ((List.range (perimeter / 2 / 2)).map fun j => sumBoxRow count perimeter (j + 1)).sum

/-- Compute the rectangular transfer sum with a hash-map cache. -/
def polygonCount : ℕ → ℕ := sumBoxes rectangleCount

/-- Compute the rectangular transfer sum with the transparent cache. -/
def polygonCountList : ℕ → ℕ := sumBoxes rectangleCountList

/-- Perimeter contribution of all boxes with this short side. -/
def rowCountList : ℕ → ℕ → ℕ := sumBoxRow rectangleCountList

/-- The transparent total splits into independent proofs for each
short side. -/
theorem polygonCountList_eq_rows (perimeter : ℕ) :
    polygonCountList perimeter =
      ((List.range (perimeter / 2 / 2)).map fun j => rowCountList perimeter (j + 1)).sum := rfl

end PEPSProofs.ReadoutBorn.Strip
