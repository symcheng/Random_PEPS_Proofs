import PEPSProofs.CheckerboardEightCenters
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.window_degree
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.split_count
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.inside_center
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.tip_center
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSpin
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localCore
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.area_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_degree, ``PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_degree, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.split_count, ``PEPSProofs.ReadoutBorn.CheckerboardEight.allowed),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.split_count, ``PEPSProofs.ReadoutBorn.CheckerboardEight.permitted),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.split_count, ``Fintype.sum_ite_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.inside_center, ``PEPSProofs.ReadoutBorn.readoutEight_torusWindowVertex_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tip_center, ``PEPSProofs.ReadoutBorn.CheckerboardNine.free_neighbors),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tip_center, ``PEPSProofs.ReadoutBorn.CheckerboardEight.inside_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tip_center, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaves),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSpin, ``PEPSProofs.ReadoutBorn.CheckerboardEight.window_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSpin, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSpin, ``PEPSProofs.ReadoutBorn.CheckerboardEight.totalCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localCore, ``PEPSProofs.ReadoutBorn.CheckerboardEight.split_count),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localCore, ``PEPSProofs.ReadoutBorn.CheckerboardEight.inside_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localCore, ``PEPSProofs.ReadoutBorn.CheckerboardEight.tip_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localCore, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEdges),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localCore, ``PEPSProofs.ReadoutBorn.CheckerboardEight.neighborhoodLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.area_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.tip_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.area_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.inside_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.area_bound, ``PEPSProofs.ReadoutBorn.closedSupportNeighborhood_card_le_five_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.area_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_occupied)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: pointwise costs, allowed vertices and total rounding budget."
