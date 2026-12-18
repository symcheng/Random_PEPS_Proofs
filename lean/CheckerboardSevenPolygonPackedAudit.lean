import PEPSProofs.CheckerboardSevenPolygonPacked
import Lean

#print axioms PEPSProofs.ReadoutBorn.closingPacked_sum
#print axioms PEPSProofs.ReadoutBorn.closingCodes_le_digit
#print axioms PEPSProofs.ReadoutBorn.accepted_word_length
#print axioms PEPSProofs.ReadoutBorn.closingCodes_center
#print axioms PEPSProofs.ReadoutBorn.closingCodes_uniform
#print axioms PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits

open Lean Elab Command

-- Check the full dependency closure of each named theorem once.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``PEPSProofs.ReadoutBorn.closingPacked_sum,
    ``PEPSProofs.ReadoutBorn.closingCodes_le_digit,
    ``PEPSProofs.ReadoutBorn.accepted_word_length,
    ``PEPSProofs.ReadoutBorn.closingCodes_center,
    ``PEPSProofs.ReadoutBorn.closingCodes_uniform,
    ``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits]
  for name in names do
    let extra := (← Lean.collectAxioms name).filter (fun n ↦ !standard.contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.closingPacked_sum, ``PEPSProofs.ReadoutBorn.closingPacked),
    (``PEPSProofs.ReadoutBorn.closingPacked_sum, ``PEPSProofs.ReadoutBorn.ContourMemoryAutomaton.packedTerminalCount_eq_sum),
    (``PEPSProofs.ReadoutBorn.closingPacked_sum, ``PEPSProofs.ReadoutBorn.closingHeading),
    (``PEPSProofs.ReadoutBorn.closingCodes_le_digit, ``PEPSProofs.ReadoutBorn.closingPacked_sum),
    (``PEPSProofs.ReadoutBorn.closingCodes_le_digit, ``PEPSProofs.ReadoutBorn.ContourMemoryAutomaton.accepted_card_le_three_pow),
    (``PEPSProofs.ReadoutBorn.closingCodes_le_digit, ``PEPSProofs.ReadoutBorn.packedDistribution_digit),
    (``PEPSProofs.ReadoutBorn.closingCodes_le_digit, ``PEPSProofs.ReadoutBorn.closingDigit),
    (``PEPSProofs.ReadoutBorn.accepted_word_length, ``PEPSProofs.ReadoutBorn.ContourMemoryAutomaton.accepted),
    (``PEPSProofs.ReadoutBorn.closingCodes_center, ``PEPSProofs.ReadoutBorn.closingCodes_le_digit),
    (``PEPSProofs.ReadoutBorn.closingCodes_center, ``PEPSProofs.ReadoutBorn.packedTurnIndex_eq),
    (``PEPSProofs.ReadoutBorn.closingCodes_center, ``PEPSProofs.ReadoutBorn.accepted_word_length),
    (``PEPSProofs.ReadoutBorn.closingCodes_uniform, ``PEPSProofs.ReadoutBorn.closingCodes_le_digit),
    (``PEPSProofs.ReadoutBorn.closingCodes_uniform, ``PEPSProofs.ReadoutBorn.packedTurnIndex_eq),
    (``PEPSProofs.ReadoutBorn.closingCodes_uniform, ``PEPSProofs.ReadoutBorn.packedTurnIndex_le),
    (``PEPSProofs.ReadoutBorn.closingCodes_uniform, ``PEPSProofs.ReadoutBorn.accepted_word_length),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits, ``PEPSProofs.ReadoutBorn.TenReturnData.data_checked),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits, ``PEPSProofs.ReadoutBorn.polygonSeries_of_closingCodes),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits, ``PEPSProofs.ReadoutBorn.closingCodes_center),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits, ``PEPSProofs.ReadoutBorn.closingCodes_uniform),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits, ``PEPSProofs.ReadoutBorn.closingStripChecked),
    (``PEPSProofs.ReadoutBorn.polygonSeries_of_closingDigits, ``PEPSProofs.ReadoutBorn.closingCentersChecked)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for packed endpoints with a forbidden final heading"
