import PEPSProofs.CheckerboardSevenBondWindowCosts
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_occupied
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_boundary
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_turns
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_eulerAt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.occupied_neighbors
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_spinAt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_polygonAt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_lawAt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_localLaw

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_occupied, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_occupied),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_boundary, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_turns, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_turns, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_eulerAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_turns),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_eulerAt, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hole_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_eulerAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.occupied_neighbors, ``PEPSProofs.ReadoutBorn.CheckerboardNine.neighbor_count),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.occupied_neighbors, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_spinAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.occupied_neighbors),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_spinAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_spinAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_polygonAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_turns),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_polygonAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_polygonAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_occupied),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_polygonAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_lawAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_polygonAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_lawAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_lawAt, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripScores),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_lawAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_localLaw, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.localLaw)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the seven-dimensional spin, Euler, polygon and strip scores"
