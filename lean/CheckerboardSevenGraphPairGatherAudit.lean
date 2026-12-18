import PEPSProofs.CheckerboardSevenGraphPairGather
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_reindex
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.paired_gather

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_reindex, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_reindex, ``PEPSProofs.ReadoutBorn.SevenBoundary.net),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_bond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather_prior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_reindex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.paired_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.merge_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.paired_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.paired_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_reindex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.paired_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.paired_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_gather)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for actual registered and merged costs with all joining labels closed"
