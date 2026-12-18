import PEPSProofs.CheckerboardSevenBondMargin
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.area_gap
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tail_rates
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.winding_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.front_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.euler_cost_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.front_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_point
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.area_gap, ``Real.log_le_sub_one_of_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.area_gap, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.base),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tail_rates, ``Real.add_one_le_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tail_rates, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.base),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.winding_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.winding_one, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.winding),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.front),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rootPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shapePrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.euler_cost_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.euler_cost_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tail_rates),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.winding_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_eq, ``Real.rpow_mul_natCast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_point, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.euler_cost_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_point, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.area_gap),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_point, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_point, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.WindowBudget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_mixture_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_point),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.front_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tail_rates),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawSeam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.winding_one)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the 31 rounding allowances and the full-color 999/1000 base"
