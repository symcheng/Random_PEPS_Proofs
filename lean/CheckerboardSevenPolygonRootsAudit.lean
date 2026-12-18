import PEPSProofs.CheckerboardSevenPolygonRoots
import Lean

#print axioms PEPSProofs.ReadoutBorn.closingRootList_size
#print axioms PEPSProofs.ReadoutBorn.closingCenters_of_table
#print axioms PEPSProofs.ReadoutBorn.closingStrips_of_table
#print axioms PEPSProofs.ReadoutBorn.closingSquare_count

open Lean Elab Command

-- Check the full dependency closure of each named theorem once.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``PEPSProofs.ReadoutBorn.closingRootList_size,
    ``PEPSProofs.ReadoutBorn.closingCenters_of_table,
    ``PEPSProofs.ReadoutBorn.closingStrips_of_table,
    ``PEPSProofs.ReadoutBorn.closingSquare_count]
  for name in names do
    let extra := (← Lean.collectAxioms name).filter (fun n ↦ !standard.contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.closingRootList_size, ``PEPSProofs.ReadoutBorn.closingRootList),
    (``PEPSProofs.ReadoutBorn.closingCenters_of_table, ``PEPSProofs.ReadoutBorn.closingRoot),
    (``PEPSProofs.ReadoutBorn.closingCenters_of_table, ``PEPSProofs.ReadoutBorn.closingDigit),
    (``PEPSProofs.ReadoutBorn.closingCenters_of_table, ``PEPSProofs.ReadoutBorn.closingCaps),
    (``PEPSProofs.ReadoutBorn.closingCenters_of_table, ``PEPSProofs.ReadoutBorn.closingCentersChecked),
    (``PEPSProofs.ReadoutBorn.closingCenters_of_table, ``PEPSProofs.ReadoutBorn.closingBatchCheck),
    (``PEPSProofs.ReadoutBorn.closingStrips_of_table, ``PEPSProofs.ReadoutBorn.closingRoot),
    (``PEPSProofs.ReadoutBorn.closingStrips_of_table, ``PEPSProofs.ReadoutBorn.closingStripChecked),
    (``PEPSProofs.ReadoutBorn.closingStrips_of_table, ``PEPSProofs.ReadoutBorn.closingBatchCheck),
    (``PEPSProofs.ReadoutBorn.closingSquare_count, ``PEPSProofs.ReadoutBorn.ClosingSquare.packedRoot_eq_3_0),
    (``PEPSProofs.ReadoutBorn.closingSquare_count, ``PEPSProofs.ReadoutBorn.closingDigit),
    (``PEPSProofs.ReadoutBorn.closingSquare_count, ``PEPSProofs.ReadoutBorn.closingRoot)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for root equalities and the unit square"
