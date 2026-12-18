import PEPSProofs.CheckerboardSevenBondTail
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_sum, ``PEPSProofs.ReadoutBorn.readoutExterior_sum_le_rooted_torus_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ShapeChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_of_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform, ``PEPSProofs.BiasConstant.uniform_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tail_rates),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.winding_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentTail_uniform),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_spin_and_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonSeriesBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ShapeChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardJointGuarantee)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for uniform exterior tails and joint sampling from the four D=7 checks"
