import PEPSProofs.CheckerboardSevenBondRowCheck
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDimension_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.rowScale_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.all_rowChecks_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_spinColumns
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinColumns_card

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDimension_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDimension),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorScale),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowFactor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDimension_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.wickEightSpinLength_two_le_of_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.wickEightSixRepresentative_mem),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq, ``PEPSProofs.ReadoutBorn.wickEightSpinLength_le_seven),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowScale),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRow_grouped),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowScale_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowScale),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowScale_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorScale),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowScale_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinDimension_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowScale_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.gaugeEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck_iff, ``le_div_iff₀),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_rowChecks_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowCheck_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_rowChecks_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedRows_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_spinColumns, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinColumns),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_spinColumns, ``Finset.mem_Icc),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinColumns_card, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinColumns)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for The 14 black and white row types as exact comparisons in natural numbers."
