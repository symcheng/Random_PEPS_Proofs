import PEPSProofs.CheckerboardSevenBondPrefix
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.closure_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.final_two
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_real
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_of_counts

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closure_bound, ``PEPSProofs.ReadoutBorn.ContourMemoryData.rooted_coefficient_le_of_simple_completion_seed_check),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closure_bound, ``PEPSProofs.ReadoutBorn.OrderSixteenRate.orderSixteen_checkedSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closure_bound, ``PEPSProofs.ReadoutBorn.eighteenSimpleTurnCompletionCard_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closure_bound, ``PEPSProofs.ReadoutBorn.OrderSixteenRate.seedWeight_start_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closure_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.closureBudget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.final_two, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.closure_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.final_two, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.closureBudget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.middleTable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.middleTerm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_real, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_real, ``List.sum_toFinset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_real),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonCounts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_of_counts, ``PEPSProofs.ReadoutBorn.manuscript_readoutPrefix_le_of_after_eighteen),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_of_counts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.middle_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.prefix_of_counts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.final_two)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Isolate the 44 polygon count comparisons. The table arithmetic does not establish the count bounds."
