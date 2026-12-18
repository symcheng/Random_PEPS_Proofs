import PEPSProofs.CheckerboardSevenSplicePass
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pass_unmarked
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pass_white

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_unmarked, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_payment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_unmarked, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_blockCost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_unmarked, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_unmarked, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_unmarked, ``PEPSProofs.ReadoutBorn.SevenBoundary.drop_block),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.reduced_port),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_payment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_blockCost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.white_transfer)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for a weighted step on independent consumed inputs, with or without an outgoing gift"
