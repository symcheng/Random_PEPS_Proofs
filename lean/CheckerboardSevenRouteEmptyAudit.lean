import PEPSProofs.CheckerboardSevenRouteEmpty
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.vacant_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.vacant_stock
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.budget_empty
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.budget_begin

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacant_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.net),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacant_entry, ``TNLean.PEPS.graphOpenRegionNetwork_eq_sum_internal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacant_stock, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacant_stock, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.vacant_stock, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacant_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.Budget),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacant_stock),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_begin, ``PEPSProofs.ReadoutBorn.SevenBoundary.Budget),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_begin, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_empty),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.budget_begin, ``PEPSProofs.ReadoutBorn.SevenBoundary.incomingCount)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Start the route with no labels and finish on the empty open region"
