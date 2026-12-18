import PEPSProofs.CheckerboardSevenGraphPairExchange
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_exchange
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_reindex
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_replace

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_exchange, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_exchange, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_exchange, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_exchange, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_exchange, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_reindex, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_reindex, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_reindex, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabelBond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_replace, ``PEPSProofs.ReadoutBorn.SevenBoundary.pairEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_replace, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_exchange)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for exchanging and renumbering a contracted bond while retaining the full input"
