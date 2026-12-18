import PEPSProofs.CheckerboardSevenBondRoute
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.route_exists
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.inversePrice_mul
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.route_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_route
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.routed_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_exists),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_pending),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Route.start),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Route.extend),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.inversePrice_mul, ``ENNReal.mul_rpow_of_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_charge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.inversePrice_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_size, ``Finset.card_le_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_size, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceSites),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_route, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlockGrowth_at_vertex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_route, ``PEPSProofs.ReadoutBorn.connected_of_mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_route, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_exists),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routed_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routed_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.paired_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routed_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.inversePrice_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routed_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.halo_potential),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.routed_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_size)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for a common reverse schedule on every exterior support and its two prices"
