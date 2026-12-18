import PEPSProofs.CheckerboardSevenPolygonMass
import Lean

#print axioms PEPSProofs.ReadoutBorn.closingBudget_sum
#print axioms PEPSProofs.ReadoutBorn.closingBudget_real
#print axioms PEPSProofs.ReadoutBorn.closingBudget_term
#print axioms PEPSProofs.ReadoutBorn.closingBudget_prefix
#print axioms PEPSProofs.ReadoutBorn.closingTailBudget_bound
#print axioms PEPSProofs.ReadoutBorn.closingTailBudget_real

open Lean Elab Command

-- Check the full dependency closure of each named theorem once.
run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``PEPSProofs.ReadoutBorn.closingBudget_sum,
    ``PEPSProofs.ReadoutBorn.closingBudget_real,
    ``PEPSProofs.ReadoutBorn.closingBudget_term,
    ``PEPSProofs.ReadoutBorn.closingBudget_prefix,
    ``PEPSProofs.ReadoutBorn.closingTailBudget_bound,
    ``PEPSProofs.ReadoutBorn.closingTailBudget_real]
  for name in names do
    let extra := (← Lean.collectAxioms name).filter (fun n ↦ !standard.contains n)
    unless extra.isEmpty do
      throwError m!"{name} uses nonstandard axioms {extra}"

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.closingBudget_sum, ``PEPSProofs.ReadoutBorn.closingBudget),
    (``PEPSProofs.ReadoutBorn.closingBudget_real, ``PEPSProofs.ReadoutBorn.closingBudget_sum),
    (``PEPSProofs.ReadoutBorn.closingBudget_term, ``PEPSProofs.ReadoutBorn.polygonCount_closingCodes),
    (``PEPSProofs.ReadoutBorn.closingBudget_term, ``PEPSProofs.ReadoutBorn.closingBudget),
    (``PEPSProofs.ReadoutBorn.closingBudget_prefix, ``PEPSProofs.ReadoutBorn.polygonPrefix_through_eighteen),
    (``PEPSProofs.ReadoutBorn.closingBudget_prefix, ``PEPSProofs.ReadoutBorn.closingBudget_term),
    (``PEPSProofs.ReadoutBorn.closingBudget_prefix, ``PEPSProofs.ReadoutBorn.closingBudget_real),
    (``PEPSProofs.ReadoutBorn.closingTailBudget_bound, ``PEPSProofs.ReadoutBorn.closingTailBudget),
    (``PEPSProofs.ReadoutBorn.closingTailBudget_real, ``PEPSProofs.ReadoutBorn.closingTailBudget_bound),
    (``PEPSProofs.ReadoutBorn.closingTailBudget_real, ``PEPSProofs.ReadoutBorn.closingTailCap)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for directional polygon prefix and tail budgets"
