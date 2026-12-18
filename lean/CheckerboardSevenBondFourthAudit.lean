import PEPSProofs.CheckerboardSevenBondFourth
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_real
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_re
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_iff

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_real, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_real),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_real, ``sq_abs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_re, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_re, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_re, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_real),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_re, ``integral_re),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMoment_re),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_real),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment, ``MeasureTheory.ofReal_integral_eq_lintegral_ofReal),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment, ``ENNReal.ofReal_pow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_eq_spinMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost_iff, ``ENNReal.rpow_le_rpow)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Exact equality between the sampling fourth moment and the finite signed permutation sum."
