import PEPSProofs.CheckerboardSevenSplicePermute
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.outgoing_value
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.flip_value
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.receiving_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.receiving_relabel
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.receiving_same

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.outgoing_value, ``PEPSProofs.ReadoutBorn.SevenBoundary.outgoing),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.outgoing_value, ``PEPSProofs.ReadoutBorn.SevenBoundary.feed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.outgoing_value, ``PEPSProofs.ReadoutBorn.SevenBoundary.port),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.outgoing_value, ``TNLean.PEPS.regionJoiningEdge_boundary),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.flip_value, ``PEPSProofs.ReadoutBorn.SevenBoundary.flipSeam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.flip_value, ``Equiv.swap_apply_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_relabel, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_relabel, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_amplitude),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_relabel, ``PEPSProofs.ReadoutBorn.SevenBoundary.flip_value),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_same, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_relabel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_same, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_law),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_same, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving_measurable)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for equality of all joining columns with arbitrary spectators"
