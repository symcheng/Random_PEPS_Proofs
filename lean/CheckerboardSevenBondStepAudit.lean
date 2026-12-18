import PEPSProofs.CheckerboardSevenBondStep
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.support_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_contribution
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.history_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_cost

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.supportCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_mean, ``ENNReal.rpow_le_rpow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_contribution, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilt_properties),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_contribution, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_integrand),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_contribution, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_contribution, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean, ``PEPSProofs.ReadoutBorn.checkerboardFrozenHistoryError_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_contribution),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.sharp_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean, ``MeasureTheory.lintegral_finsetSum'),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean, ``MeasureTheory.ofReal_integral_eq_lintegral_ofReal),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean, ``ENNReal.ofReal_sum_of_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.history_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.costBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.history_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.frozen_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.history_mean, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.support_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.history_mean, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_step, ``PEPSProofs.ReadoutBorn.checkerboardFrozenHistoryError_integrable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_step, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.history_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_step, ``MeasureTheory.integral_finsetSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_step, ``PEPSProofs.ReadoutBorn.CheckerboardBallStepBound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_cost, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_cost, ``PEPSProofs.ReadoutBorn.checkerboard_joint_of_step)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Support sums, exact binary prefactor and the conditional joint sampling guarantee."
