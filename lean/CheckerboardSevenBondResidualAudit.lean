import PEPSProofs.CheckerboardSevenBondResidual
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.reached_step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_reached
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_move
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.close_segment
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_induction
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.remainder_of_segments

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Route),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Outstanding),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Pending),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sendTo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Outstanding),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_move, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.close_segment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SegmentChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.close_segment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_before),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.close_segment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.close_segment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.close_segment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.needsSegment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_induction, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_induction, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.close_segment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_induction, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_induction, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.attach_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.remainder_of_segments, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_induction),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.remainder_of_segments, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SegmentChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.remainder_of_segments, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Route),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached_step, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached_step, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached_step, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Pending),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached_step, ``Relation.ReflTransGen.tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_reached, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Outstanding),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_reached, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_reached, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Closes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.reached_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.route_fold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_reached)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for segment composition along reachable deletion routes."
