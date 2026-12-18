import PEPSProofs.CheckerboardSevenBondFusedPrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_prices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.dimension_of_cube
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_98_14
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_686_14
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_98_98
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_686_98
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextSlot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_prices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_prices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_prices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.blackPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_prices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dimension_of_cube, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cubeBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dimension_of_cube, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.gaussianDimer_of_cubes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dimension_of_cube, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_98_14, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cubeBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_686_14, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cubeBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_98_98, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cubeBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_686_98, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cubeBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_98_14),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_686_14),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_98_98),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cube_686_98),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.dimension_of_cube),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_swap),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_dimensions, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_mono)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the price comparison for a traced white donor and a receiving singleton."
