import PEPSProofs.CheckerboardEightSquare
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.path_start
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.startCost_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.start_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.start_order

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.path_start, ``PEPSProofs.ReadoutBorn.nativeSeed_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.path_start, ``PEPSProofs.ReadoutBorn.CheckerboardNine.trace_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.startCost_pos, ``PEPSProofs.ReadoutBorn.CheckerboardEight.startCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.start_le, ``PEPSProofs.ReadoutBorn.nativePathConditionalCost_finite),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.start_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.startCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.square_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square, ``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_inactive),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square, ``PEPSProofs.ReadoutBorn.seedTorusGraphPath),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square, ``PEPSProofs.ReadoutBorn.CheckerboardEight.path_start),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square, ``PEPSProofs.ReadoutBorn.CheckerboardEight.start_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.start_order, ``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.start_order, ``PEPSProofs.ReadoutBorn.readoutEight_torus_seed_plaquette),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.start_order, ``PEPSProofs.ReadoutBorn.CheckerboardNine.after_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.start_order, ``PEPSProofs.ReadoutBorn.connected_of_mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.start_order, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 exterior square and a shared subsequent deletion order"
