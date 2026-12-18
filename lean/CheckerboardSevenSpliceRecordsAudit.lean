import PEPSProofs.CheckerboardSevenSpliceRecords
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pack_left
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pack_right
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.start_union
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_pair
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pack_left, ``PEPSProofs.ReadoutBorn.SevenBoundary.packRecords),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pack_left, ``Equiv.piFinsetUnion_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pack_right, ``PEPSProofs.ReadoutBorn.SevenBoundary.packRecords),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pack_right, ``Equiv.piFinsetUnion_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rim),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.sides_unique),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_pair, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.packRecords),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum_pair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.initial_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_energy)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for splitting the closed output register of the two-region column"
