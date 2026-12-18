import PEPSProofs.ReadoutContourCountFiniteDLongPrefixDP

/-! Kernel-checkable tables for a single tight rectangle. Each cached
row is verified by the transparent transfer at exactly one vertex. -/

namespace PEPSProofs.ReadoutBorn.Strip

abbrev TransferTable := List (Entry × ℕ)

/-- The empty starting configuration has multiplicity one. -/
def initialTable : TransferTable := [(⟨some [], 0, 0⟩, 1)]

/-- Read the one permitted terminal state for this perimeter. -/
def terminalCount (perimeter : ℕ) (table : TransferTable) : ℕ :=
  (table.lookup ⟨none, perimeter, 15⟩).getD 0

/-- Transfer over a consecutive section of a box scan. -/
def transferSection (width height perimeter first length : ℕ) (table : TransferTable) : TransferTable :=
  (List.range' first length).foldl (fun previous i => transferList width height perimeter i previous) table

/-- Independently checked sections compose without rerunning the prefix. -/
theorem transferSection_add (width height perimeter first m n : ℕ) (table : TransferTable) :
    transferSection width height perimeter first (m + n) table =
      transferSection width height perimeter (first + m) n
        (transferSection width height perimeter first m table) := by
  unfold transferSection
  rw [← List.range'_append_1, List.foldl_append]

/-- A rectangle count is the terminal lookup after scanning all its vertices. -/
theorem rectangleCountList_eq_section (width height perimeter : ℕ) :
    rectangleCountList width height perimeter =
      terminalCount perimeter (transferSection width height perimeter 0
        ((width + 1) * (height + 1)) initialTable) := by
  simp only [rectangleCountList, terminalCount, transferSection, initialTable, List.range_eq_range']

private def unpackPathPairs (base : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, code =>
    if code ≤ 1 then []
    else (code % base, (code / base) % base) :: unpackPathPairs base fuel (code / (base * base))

/-- Decode a compact cache row. The low four metadata bits store the
sides touched, and frontier endpoints are stored as digits. The checker
verifies the decoded row against the transfer independently of its source. -/
def unpackTable (base maxPairs : ℕ) (entries : List (ℕ × ℕ × ℕ)) : TransferTable :=
  entries.map fun (portCode, metadata, ways) =>
    (⟨if portCode = 0 then none else some (unpackPathPairs base maxPairs portCode),
      metadata / 16, metadata % 16⟩, ways)

/-- Check the submitted tables after each successive vertex, starting
from the supplied table. -/
def checkRows (width height perimeter : ℕ) : ℕ → TransferTable → List TransferTable → Bool
  | _, _, [] => true
  | i, table, next :: rows =>
    decide (transferList width height perimeter i table = next) &&
      checkRows width height perimeter (i + 1) next rows

/-- Cache batches can be verified separately, then concatenated. The
second batch starts from the last table of the first batch. -/
theorem checkRows_append (width height perimeter first : ℕ) (table : TransferTable)
    (before after : List TransferTable) :
    checkRows width height perimeter first table (before ++ after) =
      (checkRows width height perimeter first table before &&
        checkRows width height perimeter (first + before.length) (before.getLastD table) after) := by
  induction before generalizing first table with
  | nil => simp [checkRows]
  | cons next before ih =>
    rw [List.cons_append, checkRows, checkRows, ih, List.getLastD_cons, List.length_cons, Bool.and_assoc]
    rw [show first + (before.length + 1) = first + 1 + before.length by omega]

/-- If the consecutive cache rows pass, their last table equals the
true transfer section on the supplied starting table. -/
theorem section_eq_of_checkRows {width height perimeter first : ℕ}
    {table : TransferTable} {rows : List TransferTable}
    (h : checkRows width height perimeter first table rows = true) :
    transferSection width height perimeter first rows.length table = rows.getLastD table := by
  induction rows generalizing first table with
  | nil => rfl
  | cons next rows ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hStep, hRest⟩ := h
    rw [List.getLastD_cons, List.length_cons]
    unfold transferSection
    rw [List.range'_succ, List.foldl_cons, hStep]
    exact ih hRest

/-- Verify one supplied table for each vertex of the specified rectangle,
and read the claimed count from the final accepted configuration. -/
def checkRectangle (width height perimeter count : ℕ) (rows : List TransferTable) : Bool :=
  decide (rows.length = (width + 1) * (height + 1)) &&
    checkRows width height perimeter 0 initialTable rows &&
    decide (terminalCount perimeter (rows.getLastD initialTable) = count)

/-- Correctness of the rectangle certificate for the exact transparent
strip recurrence. -/
theorem rectangleCountList_eq_of_checked {width height perimeter count : ℕ}
    {rows : List TransferTable} (h : checkRectangle width height perimeter count rows = true) :
    rectangleCountList width height perimeter = count := by
  simp only [checkRectangle, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hLen, hRows⟩, hCount⟩ := h
  rw [rectangleCountList_eq_section, ← hLen, section_eq_of_checkRows hRows, hCount]

end PEPSProofs.ReadoutBorn.Strip
