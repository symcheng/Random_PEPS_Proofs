import PEPSProofs.CheckerboardStartingEndpoint
import PEPSProofs.CheckerboardStartingReadout
import PEPSProofs.CheckerboardStartingHaar
import PEPSProofs.CheckerboardDetachedStep
import PEPSProofs.CheckerboardScaledRotation
import Lean

#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_factor
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_white_price
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_commute
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_factor_eq
#print axioms PEPSProofs.ReadoutBorn.checkerboard_white_detached_le
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_white
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_black
#print axioms PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices
#print axioms PEPSProofs.ReadoutBorn.cbStart_price
#print axioms PEPSProofs.ReadoutBorn.cbStart_price_le
#print axioms PEPSProofs.ReadoutBorn.cbStartQ_surjective_aux
#print axioms PEPSProofs.ReadoutBorn.cbStartQ_surjective
#print axioms PEPSProofs.ReadoutBorn.cbStart_single_price
#print axioms PEPSProofs.ReadoutBorn.cbStart_local_probe
#print axioms PEPSProofs.ReadoutBorn.cbStart_discard_identity
#print axioms PEPSProofs.ReadoutBorn.cbStart_numbered_entry
#print axioms PEPSProofs.ReadoutBorn.cbStart_matrix
#print axioms PEPSProofs.ReadoutBorn.cbStart_matrix._simp_1_1
#print axioms PEPSProofs.ReadoutBorn.cbStart_native_trace
#print axioms PEPSProofs.ReadoutBorn.cbStart_compressed_trace
#print axioms PEPSProofs.ReadoutBorn.cbStart_rotated_energy
#print axioms PEPSProofs.ReadoutBorn.cbStart_realization
#print axioms PEPSProofs.ReadoutBorn.cbStart_density_measurable
#print axioms PEPSProofs.ReadoutBorn.cbStart_compressed_measurable
#print axioms PEPSProofs.ReadoutBorn.cbStart_compressed_state
#print axioms PEPSProofs.ReadoutBorn.cbStart_profile_integral
#print axioms PEPSProofs.ReadoutBorn.cbStart_error_le
#print axioms PEPSProofs.ReadoutBorn.cbStart_error_integral
#print axioms PEPSProofs.ReadoutBorn.cbStart_mean
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_haar_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_haar
#print axioms PEPSProofs.ReadoutBorn.checkerboard_measurable_observed
#print axioms PEPSProofs.ReadoutBorn.checkerboard_deleted_invariant
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_average
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_step_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_empty
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_prescribed_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_fixed
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_step
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_prescribed
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_ae_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.plan_list
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.start_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.isolated_mean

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
    (``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices, ``PEPSProofs.ReadoutBorn.checkerboard_starting_white_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices, ``PEPSProofs.ReadoutBorn.checkerboard_white_detached_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices, ``PEPSProofs.ReadoutBorn.checkerboard_starting_factor),
    (``PEPSProofs.ReadoutBorn.cbStart_price, ``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices),
    (``PEPSProofs.ReadoutBorn.cbStart_price_le, ``PEPSProofs.ReadoutBorn.cbStart_price),
    (``PEPSProofs.ReadoutBorn.cbStart_price_le, ``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices),
    (``PEPSProofs.ReadoutBorn.cbStart_single_price, ``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices),
    (``PEPSProofs.ReadoutBorn.cbStartQ_surjective, ``PEPSProofs.ReadoutBorn.cbStartQ_surjective_aux),
    -- The simplifier abstracts the local probe rewrite into this proof.
    (``PEPSProofs.ReadoutBorn.cbStart_matrix, ``PEPSProofs.ReadoutBorn.cbStart_matrix._simp_1_1),
    (``PEPSProofs.ReadoutBorn.cbStart_matrix._simp_1_1, ``PEPSProofs.ReadoutBorn.cbStart_local_probe),
    (``PEPSProofs.ReadoutBorn.cbStart_matrix, ``PEPSProofs.ReadoutBorn.cbStart_discard_identity),
    (``PEPSProofs.ReadoutBorn.cbStart_matrix, ``PEPSProofs.ReadoutBorn.cbStart_numbered_entry),
    (``PEPSProofs.ReadoutBorn.cbStart_compressed_trace, ``PEPSProofs.ReadoutBorn.cbStart_matrix),
    (``PEPSProofs.ReadoutBorn.cbStart_rotated_energy, ``PEPSProofs.ReadoutBorn.cbStart_native_trace),
    (``PEPSProofs.ReadoutBorn.cbStart_rotated_energy, ``PEPSProofs.ReadoutBorn.cbStart_compressed_trace),
    (``PEPSProofs.ReadoutBorn.cbStart_realization, ``PEPSProofs.ReadoutBorn.cbStartQ_surjective),
    (``PEPSProofs.ReadoutBorn.cbStart_realization, ``PEPSProofs.ReadoutBorn.checkerboard_starting_commute),
    (``PEPSProofs.ReadoutBorn.cbStart_realization, ``PEPSProofs.ReadoutBorn.checkerboardFamilyRotation_cutTraces),
    (``PEPSProofs.ReadoutBorn.cbStart_realization, ``PEPSProofs.ReadoutBorn.cbStart_rotated_energy),
    (``PEPSProofs.ReadoutBorn.cbStart_compressed_measurable, ``PEPSProofs.ReadoutBorn.cbStart_density_measurable),
    (``PEPSProofs.ReadoutBorn.cbStart_profile_integral, ``PEPSProofs.ReadoutBorn.cbStart_compressed_measurable),
    (``PEPSProofs.ReadoutBorn.cbStart_profile_integral, ``PEPSProofs.ReadoutBorn.cbStart_compressed_state),
    (``PEPSProofs.ReadoutBorn.cbStart_profile_integral, ``PEPSProofs.ReadoutBorn.cbStart_realization),
    (``PEPSProofs.ReadoutBorn.cbStart_profile_integral, ``PEPSProofs.FrontierFive.Cut.weighted_haar_of_measurePreserving),
    (``PEPSProofs.ReadoutBorn.cbStart_error_integral, ``PEPSProofs.ReadoutBorn.cbStart_profile_integral),
    (``PEPSProofs.ReadoutBorn.cbStart_error_integral, ``PEPSProofs.ReadoutBorn.cbStart_error_le),
    (``PEPSProofs.ReadoutBorn.cbStart_mean, ``PEPSProofs.ReadoutBorn.cbStart_error_integral),
    (``PEPSProofs.ReadoutBorn.checkerboard_starting_haar_rows, ``PEPSProofs.ReadoutBorn.cbStart_mean),
    (``PEPSProofs.ReadoutBorn.checkerboard_starting_haar_rows, ``PEPSProofs.ReadoutBorn.cbStart_price_le),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.checkerboard_rootOnly_data),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.checkerboard_observed_integrable),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.checkerboard_external_tilt_integrable),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.checkerboard_weighted_single_haar),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.cbStart_compressed_measurable),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.checkerboard_measurable_observed),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.cbStart_compressed_state),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.cbStart_realization),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.checkerboard_deleted_invariant),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan, ``PEPSProofs.ReadoutBorn.checkerboard_detached_factor),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows, ``PEPSProofs.ReadoutBorn.cbStart_single_price),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_rootOnly_data),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_average, ``PEPSProofs.ReadoutBorn.checkerboard_detached_weight),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_step_rows, ``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_step_rows, ``PEPSProofs.ReadoutBorn.checkerboard_detached_average),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_prescribed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.plan_list, ``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.endpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.start_mean, ``PEPSProofs.ReadoutBorn.cbStart_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.start_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.plan_list),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.start_mean, ``PEPSProofs.ReadoutBorn.checkerboardStartingPlanAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.isolated_mean, ``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.isolated_mean, ``PEPSProofs.ReadoutBorn.checkerboard_detached_average),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.isolated_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.plan_list),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.isolated_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.root_only_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.isolated_mean, ``PEPSProofs.ReadoutBorn.checkerboardStartingPlanAt)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for initial and isolated Gaussian estimates"
