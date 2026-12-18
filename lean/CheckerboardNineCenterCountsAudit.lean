import PEPSProofs.CheckerboardNineCenterCounts
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_occupied
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outer
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hole_four
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.free_neighbors
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_leaf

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count, ``PEPSProofs.ReadoutBorn.readoutEight_torusWindowVertex_contains_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_occupied, ``PEPSProofs.ReadoutBorn.readoutEight_torusColor_eq_one_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary, ``PEPSProofs.BiasConstant.boundary_as_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary, ``PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hole_four, ``PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hole_four, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hole_four, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.free_neighbors, ``PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.free_neighbors, ``PEPSProofs.ReadoutBorn.readoutEight_torusColor_eq_two_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.free_neighbors, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_leaf, ``PEPSProofs.ReadoutBorn.CheckerboardNine.free_neighbors),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_leaf, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_leaf, ``PEPSProofs.torus_degree_four)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 torus center, boundary, leaves and isolated holes"
