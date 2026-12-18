import PEPSProofs.CheckerboardSevenPolygonSeries
import Lean

#print axioms PEPSProofs.ReadoutBorn.closingSeed_weight
#print axioms PEPSProofs.ReadoutBorn.closingSeed_count
#print axioms PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes

open Lean Elab Command

-- Check the full dependency closure of each named theorem once.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``PEPSProofs.ReadoutBorn.closingSeed_weight,
    ``PEPSProofs.ReadoutBorn.closingSeed_count,
    ``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes]
  for name in names do
    let extra := (← Lean.collectAxioms name).filter (fun n ↦ !standard.contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.closingSeed_weight, ``PEPSProofs.ReadoutBorn.OrderSixteenRate.seedWeight),
    (``PEPSProofs.ReadoutBorn.closingSeed_weight, ``PEPSProofs.ReadoutBorn.OrderSixteenRate.project),
    (``PEPSProofs.ReadoutBorn.closingSeed_weight, ``PEPSProofs.ReadoutBorn.OrderSixteenRate.baseData),
    (``PEPSProofs.ReadoutBorn.closingSeed_count, ``PEPSProofs.ReadoutBorn.directedPolygonCount_closingCodes),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes, ``PEPSProofs.ReadoutBorn.ContourMemoryData.polygonSeries_prefix_tail_of_directed_seed_check),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes, ``PEPSProofs.ReadoutBorn.OrderSixteenRate.orderSixteen_checkedSeed),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes, ``PEPSProofs.ReadoutBorn.closingSeed_count),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes, ``PEPSProofs.ReadoutBorn.closingSeed_weight),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes, ``PEPSProofs.ReadoutBorn.closingBudget_prefix),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes, ``PEPSProofs.ReadoutBorn.closingTailBudget_real),
    (``PEPSProofs.ReadoutBorn.ContourMemoryData.polygonSeries_prefix_tail_of_directed_seed_check, ``PEPSProofs.ReadoutBorn.ContourMemoryData.rooted_coefficient_le_of_directed_seed_check),
    (``PEPSProofs.ReadoutBorn.ContourMemoryData.rooted_coefficient_le_of_directed_seed_check, ``PEPSProofs.ReadoutBorn.ContourMemoryAutomaton.accepted_card_le_from_seed)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for directed contour series and finite seed"
