import PEPSProofs.CheckerboardNineFields
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.crossing
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.physical_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.field_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.field_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.boundary_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.seam
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.crossing, ``PEPSProofs.ReadoutBorn.CheckerboardNine.boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.crossing),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.gauge_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.physical_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_le, ``PEPSProofs.ReadoutBorn.wickGraphSpinWeight_le_gauged_of_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.total),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_sum, ``PEPSProofs.ReadoutBorn.sum_wickSupportFields_fixed_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_sum, ``PEPSProofs.ReadoutBorn.CheckerboardNine.field_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.field_sum, ``PEPSProofs.ReadoutBorn.wickSpinStates_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.boundary_price, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ratio_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardNine.field_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardNine.seam),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardNine.boundary_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields, ``TNLean.PEPS.card_incidentEdge),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields, ``PEPSProofs.ReadoutBorn.torus_rootedDeletionPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fields, ``PEPSProofs.ReadoutBorn.twice_wickLostInteriorEdges_add_boundary)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 sum over all measured-root torus fields"
