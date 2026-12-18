import PEPSProofs.CheckerboardSevenBondHolder
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_inside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_integrand
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.conditional_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tilted_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_mean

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_inside, ``PEPSProofs.ReadoutBorn.readoutCut_inside_integral_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.magnitude_inside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_magnitude),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_integrand, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_magnitude),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_integrand, ``PEPSProofs.ReadoutBorn.deletionForwardRatio_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.conditional_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fourth_inside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.conditional_bound, ``PEPSProofs.ReadoutBorn.readout_nearHalf_coreHolder),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.conditional_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_magnitude),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.conditional_bound, ``PEPSProofs.ReadoutBorn.deletionForwardRatio_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.conditional_bound, ``ENNReal.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilted_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.conditional_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilted_bound, ``PEPSProofs.ReadoutBorn.readoutCut_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilted_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilt_properties),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilted_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_integrand),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_mean, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_mean, ``MeasureTheory.lintegral_congr_ae)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Conditional fourth and two 8/3 moments on the selected squares."
