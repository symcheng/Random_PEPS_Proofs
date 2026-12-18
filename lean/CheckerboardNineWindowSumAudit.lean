import PEPSProofs.CheckerboardNineWindowSum
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.center_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.face_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.score_split
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_center_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.sum_face_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.score_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.shape_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.window_identity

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.score_split, ``PEPSProofs.ReadoutBorn.CheckerboardNine.center_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.score_split, ``PEPSProofs.ReadoutBorn.CheckerboardNine.face_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_center_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_occupied),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_center_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outer),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_center_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_center_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_leaf),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_face_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_face_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.correction_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_hole_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outer),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_turn),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.score_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.score_split),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.score_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.penalty_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.score_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_center_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.score_log, ``PEPSProofs.ReadoutBorn.CheckerboardNine.sum_face_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.window_identity, ``PEPSProofs.ReadoutBorn.CheckerboardNine.score_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.window_identity, ``PEPSProofs.ReadoutBorn.CheckerboardNine.shape_log)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 identity of the actual window sum and support charges"
