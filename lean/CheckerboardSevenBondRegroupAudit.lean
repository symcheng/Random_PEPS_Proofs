import PEPSProofs.CheckerboardSevenBondRegroup
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.split_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.marks_sign
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum_field
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.label_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_fields
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.rootSign_norm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_fields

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.split_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.splitIndices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.split_sum, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marks_sign, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.signedMark),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marks_sign, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marks_sign, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selected),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.marks_sign, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rootSign),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum_field, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum_field, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinField),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum_field, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.physical),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum_field, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.virtualEdges),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.label_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.marks_sign),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.label_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fixedSum_field),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.label_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.selectedSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.label_sum, ``Finset.sum_comm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_fields, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.split_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_fields, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.label_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_fields, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rootSign_norm, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rootSign),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rootSign_norm, ``norm_prod),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_fields),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.masks_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rootSign_norm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_le, ``norm_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_fields, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_fields, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_le_fields, ``Complex.re_le_norm)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Collect labels before taking norms and control all sixteen root orientations."
