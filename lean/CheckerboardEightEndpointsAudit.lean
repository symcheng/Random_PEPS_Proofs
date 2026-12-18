import PEPSProofs.CheckerboardEightEndpoints
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.edge_mul
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.lift_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.lift_site
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.lift_interior
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_mul, ``PEPSProofs.ReadoutBorn.supportEdgeProduct),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_product, ``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_product, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_one, ``PEPSProofs.ReadoutBorn.CheckerboardEight.boundary_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_site, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_interior, ``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_interior, ``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_interior, ``PEPSProofs.ReadoutBorn.supportEdgeProduct_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_interior, ``PEPSProofs.ReadoutBorn.CheckerboardEight.gauge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_interior),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lift_site),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.edge_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_bound, ``PEPSProofs.ReadoutBorn.supportEdgeProduct_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.endpoint_bound, ``Finset.prod_le_prod₀)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for actual support degrees at both ends of retained bonds"
