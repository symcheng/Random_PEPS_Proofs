import PEPSProofs.CheckerboardScaledBorn
import PEPSProofs.CheckerboardScaledLocal
import PEPSProofs.CheckerboardScaledTorus
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.mean_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.X_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.Y_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.Y_eq_X
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.mean_input
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.R_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.spectator_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.normalize_square
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_normalize
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.signed_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.signed_normalize
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.physical_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.fresh_updates
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.arm_start
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.arm_detached
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.arm_update
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.local_step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.all_white_le_arm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.arm_white
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.projection
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.joint_of_witnesses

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
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.X_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardScale.mean_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.X_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scale_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.Y_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardScale.mean_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.Y_nonneg, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scale_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.Y_eq_X, ``PEPSProofs.ReadoutBorn.checkerboard_child_no_spectators),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.mean_input, ``PEPSProofs.ReadoutBorn.checkerboard_input_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.mean_input),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.R_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_input),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.mean_input),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.R_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_input),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.spectator_empty, ``PEPSProofs.ReadoutBorn.CheckerboardScale.spectator_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_normalize, ``PEPSProofs.ReadoutBorn.CheckerboardScale.normalize_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_normalize, ``PEPSProofs.ReadoutBorn.CheckerboardScale.row_comparison),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.signed_normalize, ``PEPSProofs.ReadoutBorn.CheckerboardScale.signed_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.signed_normalize, ``PEPSProofs.ReadoutBorn.CheckerboardScale.signed_comparison),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.physical_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.born_prices),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.physical_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.physical_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.physical_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.checkerboard_selected_squares),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.checkerboard_empty_row_comparison),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.physical_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.Y_eq_X),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.spectator_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.mixed_normalize),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices, ``PEPSProofs.ReadoutBorn.CheckerboardScale.signed_normalize),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.fresh_updates, ``PEPSProofs.ReadoutBorn.CheckerboardScale.updates_of_prices),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.fresh_updates, ``PEPSProofs.ReadoutBorn.CheckerboardScale.finite_prices),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_start, ``PEPSProofs.ReadoutBorn.CheckerboardScale.starting_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_start, ``PEPSProofs.ReadoutBorn.CheckerboardScale.start_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_detached, ``PEPSProofs.ReadoutBorn.CheckerboardScale.detached_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_detached, ``PEPSProofs.ReadoutBorn.CheckerboardScale.isolated_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_detached, ``PEPSProofs.ReadoutBorn.CheckerboardScale.detached_child),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_update, ``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_detached),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_update, ``PEPSProofs.ReadoutBorn.CheckerboardScale.fresh_updates),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.local_step, ``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_detached),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.local_step, ``PEPSProofs.ReadoutBorn.CheckerboardScale.fresh_updates),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.all_white_le_arm, ``PEPSProofs.ReadoutBorn.CheckerboardScale.white_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_white, ``PEPSProofs.ReadoutBorn.cbWhite_layout_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_white, ``PEPSProofs.ReadoutBorn.cbLayout_verified),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.projection, ``PEPSProofs.ReadoutBorn.CheckerboardStar.starTorus_margin_decay),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.projection, ``PEPSProofs.ReadoutBorn.CheckerboardScale.all_white_le_arm),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.projection, ``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_start),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.projection, ``PEPSProofs.ReadoutBorn.CheckerboardScale.local_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.projection, ``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_update),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.projection, ``PEPSProofs.ReadoutBorn.CheckerboardScale.arm_white),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.joint_of_witnesses, ``PEPSProofs.ReadoutBorn.checkerboard_joint_of_successor_means),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.joint_of_witnesses, ``PEPSProofs.ReadoutBorn.CheckerboardScale.projection)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for conditional Gaussian cut means and the joint checkerboard guarantee"
