import PEPSProofs.CheckerboardSevenBondCharge
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_count
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_targets
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_exp
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.paired_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_price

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_count, ``PEPSProofs.ReadoutBorn.CheckerboardSevenBlock.capacity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_targets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_targets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operationCharge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_targets, ``PEPSProofs.ReadoutBorn.checkerboardSevenInverseEndpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_targets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_exp, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_targets),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_exp, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.expMinorant_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.paired_price, ``ENNReal.ofReal_rpow_of_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.paired_price, ``Real.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_exp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.paired_price)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the 27 paired operation prices at D=7"
