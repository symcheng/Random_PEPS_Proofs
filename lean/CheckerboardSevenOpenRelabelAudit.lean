import PEPSProofs.CheckerboardSevenOpenRelabel
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.relabel_at
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.relabel_law
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.relabel_row
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.relabel_local
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.relabel_amplitude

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_at, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabelIndex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_at, ``PEPSProofs.FrontierFive.Cut.boundary_of_not_internal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_law, ``MeasureTheory.measurePreserving_pi),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_law, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_row, ``PEPSProofs.ReadoutBorn.coordinate_reindexSample),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_local, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_row),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_local, ``PEPSProofs.partialAmplitude),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_amplitude, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_local),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_amplitude, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_at)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for permutations of the virtual labels at active and identity sites"
