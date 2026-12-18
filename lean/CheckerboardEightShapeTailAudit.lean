import PEPSProofs.CheckerboardEightShapeTail
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.rates
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.winding_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.prefactor_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.weighted_shape
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.size_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_window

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rates, ``PEPSProofs.ReadoutBorn.CheckerboardEight.decay),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rates, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rate),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.winding_one, ``PEPSProofs.ReadoutBorn.CheckerboardEight.winding),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.winding_one, ``Real.one_le_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.prefactor_eq, ``Real.rpow_mul_natCast),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.prefactor_eq, ``Real.mul_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.prefactor_eq, ``Real.exp_nat_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.weighted_shape, ``PEPSProofs.ReadoutBorn.CheckerboardEight.WindowBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.weighted_shape, ``PEPSProofs.ReadoutBorn.CheckerboardEight.law_decay),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.weighted_shape, ``PEPSProofs.ReadoutBorn.CheckerboardEight.prefactor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.weighted_shape, ``PEPSProofs.ReadoutBorn.CheckerboardEight.shapeCharge),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.size_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.weighted_shape),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.size_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.mixture_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.size_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rates),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.size_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.winding_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.size_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.seam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.size_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window, ``PEPSProofs.BiasConstant.uniform_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window, ``PEPSProofs.ReadoutBorn.readoutExterior_sum_le_rooted_torus_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.shape_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rates),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.winding_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.seam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.tail_of_window),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_window, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rates)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: reduce sampling to the colored window bound and the finite tables."
