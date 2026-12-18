import PEPSProofs.CheckerboardEightSampling
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.sum_moments
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_tail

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_moments, ``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_moments, ``PEPSProofs.ReadoutBorn.CheckerboardEight.startCost_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_moments, ``PEPSProofs.ReadoutBorn.CheckerboardEight.shape_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_moments, ``PEPSProofs.ReadoutBorn.CheckerboardEight.Tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.step, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_moments),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.history_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.step, ``PEPSProofs.ReadoutBorn.checkerboardFrozenHistoryError_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.step, ``PEPSProofs.ReadoutBorn.CheckerboardEight.startCost_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_tail, ``PEPSProofs.ReadoutBorn.CheckerboardEight.step),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_tail, ``PEPSProofs.ReadoutBorn.checkerboard_joint_of_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_tail, ``Real.log_neg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_tail, ``Real.exp_log)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: fixed and adaptive sampling from the same colored tail."
