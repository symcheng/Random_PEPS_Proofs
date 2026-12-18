import PEPSProofs.CheckerboardEightBudget
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.lower
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.shift_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.rank_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.poly_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.root_base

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lower, ``PEPSProofs.ReadoutBorn.CheckerboardEight.poly),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.lower, ``Real.sum_le_exp_of_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.shift_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.shift_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.shift_le, ``Real.log_two_gt_d9),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.shift_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.poly_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rank_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rank_pos, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rank),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_base, ``PEPSProofs.ReadoutBorn.CheckerboardEight.base),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_base, ``PEPSProofs.ReadoutBorn.CheckerboardEight.spin)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Taylor and logarithm bounds on both checkerboard colors"
