import PEPSProofs.CheckerboardNineSquare
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.square_order
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.ball_square
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.trace_square
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_square
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.seedCost_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.seed_le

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ball_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.square_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ball_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_inactive),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ball_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.ball_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.square_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_path),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_square, ``PEPSProofs.ReadoutBorn.seedTorusGraphPath),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ball_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_square, ``PEPSProofs.ReadoutBorn.readoutEight_torus_seed_plaquette),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_square, ``PEPSProofs.ReadoutBorn.connected_of_mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.seed_le, ``PEPSProofs.ReadoutBorn.nativePathConditionalCost_finite)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 shared starting square"
