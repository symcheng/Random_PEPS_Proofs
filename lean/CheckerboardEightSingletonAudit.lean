import PEPSProofs.CheckerboardEightSingleton
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.block_add
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.lower_fourth
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.single_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.rows_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.paid_single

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.block_add, ``Real.exp_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lower_fourth, ``Real.sum_le_exp_of_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lower_fourth, ``Real.exp_nat_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.single_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lower_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.single_bound, ``PEPSProofs.ReadoutBorn.inverseFourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rows_le, ``Nat.pow_le_pow_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_single, ``PEPSProofs.ReadoutBorn.CheckerboardEight.single_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_single, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rows_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_single, ``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_single, ``ENNReal.ofReal_pow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.paid_single, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 ordinary singleton inverse prices on the whole permitted color"
