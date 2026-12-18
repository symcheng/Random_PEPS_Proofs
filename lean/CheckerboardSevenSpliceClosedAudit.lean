import PEPSProofs.CheckerboardSevenSpliceClosed
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.labels_closed
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.start_labels
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.start_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.labels_closed, ``PEPSProofs.ReadoutBorn.SevenBoundary.labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.labels_closed, ``PEPSProofs.ReadoutBorn.splitDimerBoundary),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.labels_closed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.labels_open),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_earlier),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.recordsIn),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_norm, ``EuclideanSpace.norm_sq_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.denominator_powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_energy)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the original closed labels at the all-zero external input"
