import PEPSProofs.CheckerboardSevenRouteInduction
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.route_site
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.route_sites
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.move_budget
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.route_budget
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.shared_by_route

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.route_site, ``Finset.ext),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.route_sites, ``PEPSProofs.ReadoutBorn.SevenBoundary.route_site),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.move_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.move_budget, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_drop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.move_budget, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_light),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.move_budget, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_dimer),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.move_budget, ``PEPSProofs.ReadoutBorn.SevenBoundary.route_site),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.move_budget, ``PEPSProofs.ReadoutBorn.SevenBoundary.route_sites),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.route_budget, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_empty),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.route_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.route_budget, ``PEPSProofs.ReadoutBorn.SevenBoundary.move_budget),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_by_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_by_route, ``PEPSProofs.ReadoutBorn.SevenBoundary.shared_active),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_by_route, ``PEPSProofs.ReadoutBorn.SevenBoundary.budget_begin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_by_route, ``PEPSProofs.ReadoutBorn.SevenBoundary.route_budget)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Induction over every checkerboard route with the nine mixed dimer estimates as input"
