import PEPSProofs.CheckerboardDirectStep
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.measurable_summand
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.history_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.step_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.step_of_moments
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform_step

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.measurable_summand, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.measurable_summand, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.measurable_summand, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.measurable_summand, ``PEPSProofs.ReadoutBorn.deletionSharpActivity_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.history_mean, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.measurable_summand),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.history_mean, ``PEPSProofs.ReadoutBorn.checkerboardFrozenHistoryError_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.history_mean, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.history_mean, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_fractional),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_one, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_one, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.frozen_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_one, ``PEPSProofs.ReadoutBorn.sum_bornHistoryMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_of_moments, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.history_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_of_moments, ``PEPSProofs.ReadoutBorn.checkerboardFrozenHistoryError_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform_step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.uniform_step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.step_of_moments)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for one-step TV after integration and summation over histories"
