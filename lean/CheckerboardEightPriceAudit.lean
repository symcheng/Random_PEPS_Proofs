import PEPSProofs.CheckerboardEightPrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.price_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.root_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.cost_product
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.price_activity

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.price_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_bound, ``Real.log_le_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.root_bound, ``Real.log_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.cost_product, ``Real.exp_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.cost_product, ``Finset.mul_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.price_activity, ``PEPSProofs.ReadoutBorn.CheckerboardEight.activity),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.price_activity, ``PEPSProofs.ReadoutBorn.CheckerboardEight.cost_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.price_activity, ``PEPSProofs.ReadoutBorn.CheckerboardEight.root_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.price_activity, ``ENNReal.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.price_activity, ``ENNReal.ofReal_rpow_of_nonneg)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 square-root activity, including boundary and seam charges"
