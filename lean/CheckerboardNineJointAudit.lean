import PEPSProofs.CheckerboardNineJoint
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_input
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.joint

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ActiveCut),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut, ``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut, ``PEPSProofs.ReadoutBorn.deletionExteriorWeight_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut, ``PEPSProofs.ReadoutBorn.readoutCut_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_input, ``PEPSProofs.ReadoutBorn.CheckerboardNine.active_cut),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_input, ``PEPSProofs.ReadoutBorn.CheckerboardNine.input_of_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent, ``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent_of_inverse),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent, ``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_of_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_input),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent, ``PEPSProofs.ReadoutBorn.CheckerboardNine.seedCost_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint, ``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint, ``PEPSProofs.ReadoutBorn.CheckerboardNine.dimer_input)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D ≥ 9 on independent sets and both checkerboard colors"
