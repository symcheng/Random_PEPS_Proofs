import PEPSProofs.CheckerboardSevenBondVisible
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.dark_trace_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_single
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_single
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_receipt_table
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_pair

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dark_trace_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.blackPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dark_trace_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dark_trace_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dark_trace_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.dark_trace_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_weaken),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_receipt_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_receipt_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_receipt_table, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_receipt_table, ``PEPSProofs.ReadoutBorn.checkerboardSevenInverseEndpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_joined),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.traced_receipt_table),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_pair, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment.mono_cost)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for actual one- and two-gift receipts without a selected black row."
