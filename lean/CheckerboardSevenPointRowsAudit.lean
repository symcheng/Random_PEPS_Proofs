import PEPSProofs.CheckerboardSevenPointRows
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rows_pos
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sum_picked
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_field
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_square
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_rows

open Lean Elab Command

-- Check the transitive axioms of public project theorems, including imported proof terms.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants do
    if (`PEPSProofs).isPrefixOf name then
      if let .thmInfo _ := info then
        let axioms ← Lean.collectAxioms name
        let extra := axioms.filter (fun axiomName ↦ !standard.contains axiomName)
        unless extra.isEmpty do
          throwError m!"{name} uses nonstandard axioms: {extra}"
        count := count + 1
  unless count > 0 do
    throwError "No PEPSProofs theorems found"
  logInfo m!"Checked axioms for {count} PEPSProofs theorem declarations"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_pos, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowCount),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_picked, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowCount),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_picked, ``PEPSProofs.ReadoutBorn.SevenBoundary.pickRow),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_picked, ``PEPSProofs.ReadoutBorn.effectWeight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_field, ``PEPSProofs.ReadoutBorn.SevenBoundary.physicalField),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_field, ``PEPSProofs.ReadoutBorn.weightedRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_field, ``Real.sqrt_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_square, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_field),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_square, ``PEPSProofs.ReadoutBorn.effectWeight_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_square, ``Real.sq_sqrt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_rows, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_square),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_rows, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_picked),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_rows, ``Fintype.sum_sum_type)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for one selected or two traced physical rows at the active singleton"
