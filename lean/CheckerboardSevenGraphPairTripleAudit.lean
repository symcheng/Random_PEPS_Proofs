import PEPSProofs.CheckerboardSevenGraphPairTriple
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.shared_dimer
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.shared_pair_dark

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.shared_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_dimer, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_pair_dark, ``PEPSProofs.ReadoutBorn.SevenBoundary.transmit_edge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_pair_dark, ``PEPSProofs.ReadoutBorn.SevenBoundary.shared_received),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_pair_dark, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_pair_two)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Two- and three-site dimer segments with the original conditional readout budgets"
