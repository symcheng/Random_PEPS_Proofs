import PEPSProofs.CheckerboardSevenSpliceDrop
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.receiving_unit
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.receiving_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.receiving_zero
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.drop_block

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_le_columns),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.outgoing_value),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_same),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_nonzero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.feed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_block, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_union_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_block, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_block, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_block, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.drop_block, ``PEPSProofs.ReadoutBorn.SevenBoundary.blockCost)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the unmarked transfer with arbitrary correlated spectators"
