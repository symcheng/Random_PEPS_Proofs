import PEPSProofs.CheckerboardSevenBondCuts
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_route
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_estimate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_of_sum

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_quarter),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.routed_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.holderBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_route, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shapePrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_product, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.holderBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_product, ``ENNReal.mul_rpow_of_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_product, ``ENNReal.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_estimate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exterior_route),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_estimate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_route),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_estimate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.holder_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_estimate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_estimate, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_of_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cut_estimate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_of_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_of_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.MomentTail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_of_sum, ``ENNReal.ofReal_sum_of_nonneg)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the shared product budget and fourth root on exterior components."
