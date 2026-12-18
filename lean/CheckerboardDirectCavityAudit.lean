import PEPSProofs.CheckerboardDirectCavity
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.costs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.prices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.one_le_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.charges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.row_prices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.charges, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.one_le_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.charges, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.costs),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.row_prices, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.prices),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.row_prices, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.costs),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.root),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.nonroot),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.row_prices),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.one_le_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.plan_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.charges),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.step),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_plan),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.cost_adjusted),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_congr_off),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.cavity, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_lintegral)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for direct torus cavity charges and exterior weighting"
