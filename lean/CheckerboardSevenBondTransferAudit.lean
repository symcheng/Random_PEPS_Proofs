import PEPSProofs.CheckerboardSevenBondTransfer
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_move
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.transfer_cases
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.segments_of_transfer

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SmallTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.transfer_cases, ``PEPSProofs.ReadoutBorn.CheckerboardSevenBlock.capacity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segments_of_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Transfers),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segments_of_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SegmentChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segments_of_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segments_of_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segments_of_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segments_of_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pair_move)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Check reduction to the small traced number and positive transfer segments."
