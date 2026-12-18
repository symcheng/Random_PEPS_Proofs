import PEPSProofs.CheckerboardNineNeighborhood
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fee_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.neighborhood_counts
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fee_of_core
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_loss
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fee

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.neighborhood_counts, ``PEPSProofs.ReadoutBorn.readoutEight_ring_degree_identity),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.neighborhood_counts, ``PEPSProofs.ReadoutBorn.checkerboard_leafCount),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.neighborhood_counts, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_of_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.neighborhood_counts),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_of_core, ``PEPSProofs.ReadoutBorn.readoutEight_boundary_core_add_leaves),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_of_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_loss, ``PEPSProofs.ReadoutBorn.torus_closedNeighborhood_perimeter_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_loss, ``PEPSProofs.ReadoutBorn.readoutEight_ring_degree_identity),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fee, ``PEPSProofs.ReadoutBorn.readoutEight_torus_core_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.torus_fee, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_of_core)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 independent packing and core/leaf geometry"
