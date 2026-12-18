import PEPSProofs.CheckerboardSevenSpliceTransfer
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_union
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.marked_transfer
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.charge_marked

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.marked_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.marked_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.marked_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.invariant_front),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.marked_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.marked_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pivot),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.marked_transfer),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.cost_initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial_marked),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_marked, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the marked transfer conditional on rotation covariance at one active site"
