import PEPSProofs.CheckerboardSevenBondReport
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_binary
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_restrict
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.restrict_univ
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.report_insert
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.det_readout
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.determinant_exterior
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_congr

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_binary, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.normalized_coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_binary, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_binary, ``PEPSProofs.ReadoutBorn.doubleContraction_weightedOperators_im),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_binary, ``PEPSProofs.ReadoutBorn.effectWeight_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_restrict),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_binary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrict_univ, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictTo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.report_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_update),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.report_insert, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_restrict),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.report_insert, ``PEPSProofs.ReadoutBorn.extendReport),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_readout, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.report_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_readout, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrict_univ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_readout, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_restrict),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_readout, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.determinant_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.determinant_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.det_readout),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.determinant_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contract_restrict),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.determinant_exterior, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_congr, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Original binary report determinant in the marked graph expansion"
