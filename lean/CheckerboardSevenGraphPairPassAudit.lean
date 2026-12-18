import PEPSProofs.CheckerboardSevenGraphPairPass
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_input_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_input_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_input_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_input_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.pass_unmarked),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_input_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimerLaunch),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairBill),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_drop, ``PEPSProofs.ReadoutBorn.SevenBoundary.pendingMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.pass_white),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_input_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimerLaunch),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairBill),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.pendingMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_send, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposit)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for weighted one-step transfer for a genuine dimer on the current graph"
