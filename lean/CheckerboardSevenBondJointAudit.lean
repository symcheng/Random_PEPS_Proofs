import PEPSProofs.CheckerboardSevenBondJoint
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.white_history
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_history, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_history, ``PEPSProofs.ReadoutBorn.history),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_history, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.MomentTail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_of_spinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail, ``PEPSProofs.ReadoutBorn.connected_of_mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.torusPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.holderBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.MomentTail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_cost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound_of_momentTail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail, ``PEPSProofs.ReadoutBorn.CheckerboardJointGuarantee)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Both binary sampling protocols, explicitly conditional on spin rows, two inverse moments and their joint tail."
