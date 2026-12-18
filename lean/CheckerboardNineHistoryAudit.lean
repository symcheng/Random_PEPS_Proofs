import PEPSProofs.CheckerboardNineHistory
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fee_split
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.component
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.step_of_inverse
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent_of_inverse
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_inverse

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.component, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_split),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.component, ``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_of_core),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_split, ``PEPSProofs.ReadoutBorn.CheckerboardNine.orderFee),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fee_split, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leafFee),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.component, ``PEPSProofs.ReadoutBorn.CheckerboardNine.packed_activity),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.component, ``PEPSProofs.ReadoutBorn.CheckerboardNine.order_le_charge),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.component, ``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.component, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.component, ``PEPSProofs.ReadoutBorn.connected_of_mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.step_of_inverse, ``PEPSProofs.ReadoutBorn.CheckerboardNine.shape_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.step_of_inverse, ``PEPSProofs.ReadoutBorn.CheckerboardNine.component),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.step_of_inverse, ``PEPSProofs.ReadoutBorn.CheckerboardNine.charge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.step_of_inverse, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_of_moments),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent_of_inverse, ``PEPSProofs.ReadoutBorn.CheckerboardNine.step_of_inverse),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent_of_inverse, ``PEPSProofs.ReadoutBorn.checkerboard_joint_of_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_inverse, ``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_independent_of_inverse),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_inverse, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack_adj)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 conditional Born sampling"
