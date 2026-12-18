import PEPSProofs.CheckerboardDirectSampling
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.joint_independent
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.joint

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.joint_independent, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.joint_independent, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.exterior_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.joint_independent, ``PEPSProofs.ReadoutBorn.checkerboard_joint_of_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.joint, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.joint_independent),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.joint, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack_adj)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for fixed and adaptive binary sampling at bond dimension at least ten"
