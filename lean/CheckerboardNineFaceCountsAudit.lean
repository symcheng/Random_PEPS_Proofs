import PEPSProofs.CheckerboardNineFaceCounts
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.face_formula
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.color_compatible
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.edge_cost
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.corner_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_touches
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hits
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.square_formula
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.edge_cost, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges, ``PEPSProofs.ReadoutBorn.CheckerboardNine.edge_cost),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges, ``PEPSProofs.BiasConstant.ring_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges, ``PEPSProofs.BiasConstant.ringCost_symm),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges, ``PEPSProofs.BiasConstant.directions_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_touches, ``PEPSProofs.ReadoutBorn.CheckerboardNine.corner_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.square_formula, ``PEPSProofs.ReadoutBorn.CheckerboardNine.face_formula),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.square_formula, ``PEPSProofs.ReadoutBorn.CheckerboardNine.color_compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.square_formula, ``PEPSProofs.BiasConstant.east_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_oriented),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn, ``PEPSProofs.ReadoutBorn.CheckerboardNine.square_formula),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hits),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_touches),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_oriented),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside, ``PEPSProofs.ReadoutBorn.CheckerboardNine.square_formula),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_square_edges),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside, ``PEPSProofs.ReadoutBorn.readoutEight_ring_degree_identity),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside, ``PEPSProofs.torus_degree_four)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 exact turn and exterior edge sums in every orientation"
