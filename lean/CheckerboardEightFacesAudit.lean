import PEPSProofs.CheckerboardEightFaces
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_orbit
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.turns
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.ring_edges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.neighborhood_edges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEdges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEuler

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_orbit, ``PEPSProofs.ReadoutBorn.CheckerboardEight.orbit_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_orbit, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.turns, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.turns, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ring_edges, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.ring_edges, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.neighborhood_edges, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.neighborhood_edges, ``PEPSProofs.ReadoutBorn.supportBoundaryCount_add_twice_internal),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.neighborhood_edges, ``PEPSProofs.ReadoutBorn.readoutEight_ring_degree_identity),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEdges, ``PEPSProofs.ReadoutBorn.CheckerboardEight.ring_edges),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEdges, ``PEPSProofs.ReadoutBorn.CheckerboardEight.neighborhood_edges),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEdges, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_occupied),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEdges, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEuler, ``PEPSProofs.ReadoutBorn.CheckerboardEight.turns),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEuler, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hole_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEuler, ``PEPSProofs.ReadoutBorn.CheckerboardEight.eulerCharge)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: oriented face counts, ring edges and the Euler correction."
