import PEPSProofs.CheckerboardSixSampling
import Lean

-- The eight witness proofs are supplied and audited separately in SixVerified.
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_factor_eq
#print axioms PEPSProofs.ReadoutBorn.checkerboard_white_detached_le
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_white
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_black
#print axioms PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices
#print axioms PEPSProofs.ReadoutBorn.cbStart_mean
#print axioms PEPSProofs.ReadoutBorn.checkerboard_starting_haar_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_of_plan
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_average
#print axioms PEPSProofs.ReadoutBorn.cbStart_price
#print axioms PEPSProofs.ReadoutBorn.cbStart_price_le
#print axioms PEPSProofs.ReadoutBorn.cbStart_single_price
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_step_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_prescribed_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_fixed
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_step
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_prescribed
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_prices_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_white_cross
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_black_prices
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_triangle
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_mixed
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_charge_scale
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_scale
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_congr
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_charge_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_step_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_torus
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_update_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_update_scale
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_raw_update
#print axioms PEPSProofs.ReadoutBorn.cbArmBorn_update
#print axioms PEPSProofs.ReadoutBorn.cbGeneration_margin
#print axioms PEPSProofs.ReadoutBorn.cbArm_cost_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbArm_cost_step
#print axioms PEPSProofs.ReadoutBorn.cbArm_white
#print axioms PEPSProofs.ReadoutBorn.cbArm_branch
#print axioms PEPSProofs.ReadoutBorn.cbArm_card
#print axioms PEPSProofs.ReadoutBorn.cbArm_branch_bound
#print axioms PEPSProofs.ReadoutBorn.cbWhite_mono
#print axioms PEPSProofs.ReadoutBorn.cbWhite_matrix_bound
#print axioms PEPSProofs.ReadoutBorn.cbWhite_input_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbWhite_torus
#print axioms PEPSProofs.ReadoutBorn.cbArm_error_empty
#print axioms PEPSProofs.ReadoutBorn.cbArm_terminal
#print axioms PEPSProofs.ReadoutBorn.cbArm_torus_product
#print axioms PEPSProofs.ReadoutBorn.cbArm_old_endpoint
#print axioms PEPSProofs.ReadoutBorn.cbArm_torus_old
#print axioms PEPSProofs.ReadoutBorn.cbArm_shape_rotation
#print axioms PEPSProofs.ReadoutBorn.cbArm_source_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbArm_source_chart
#print axioms PEPSProofs.ReadoutBorn.cbArm_star_child
#print axioms PEPSProofs.ReadoutBorn.cbWhite_scalar_source
#print axioms PEPSProofs.ReadoutBorn.cbArm_black_source
#print axioms PEPSProofs.ReadoutBorn.cbArm_no_spectators
#print axioms PEPSProofs.ReadoutBorn.cbArm_input_eq_traced
#print axioms PEPSProofs.ReadoutBorn.cbArm_black_traced
#print axioms PEPSProofs.ReadoutBorn.cbArm_traced_le
#print axioms PEPSProofs.ReadoutBorn.cbArm_input_white
#print axioms PEPSProofs.ReadoutBorn.cbArm_last_white
#print axioms PEPSProofs.ReadoutBorn.cbArm_scalar_rate_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbArm_scalar_local
#print axioms PEPSProofs.ReadoutBorn.cbArm_schedule_card
#print axioms PEPSProofs.ReadoutBorn.cbArm_pick_eq
#print axioms PEPSProofs.ReadoutBorn.cbArm_scalar_prefix
#print axioms PEPSProofs.ReadoutBorn.cbArm_schedule_live
#print axioms PEPSProofs.ReadoutBorn.cbArm_torus_scalar
#print axioms PEPSProofs.ReadoutBorn.cbArm_singleton_start
#print axioms PEPSProofs.ReadoutBorn.cbArm_singleton_empty
#print axioms PEPSProofs.ReadoutBorn.cbArm_singleton_prefix
#print axioms PEPSProofs.ReadoutBorn.cbArm_torus_singleton
#print axioms PEPSProofs.ReadoutBorn.cbArm_matrix_price
#print axioms PEPSProofs.ReadoutBorn.cbArm_price
#print axioms PEPSProofs.ReadoutBorn.cbWhite_product_bound
#print axioms PEPSProofs.ReadoutBorn.cbArm_haar_product
#print axioms PEPSProofs.ReadoutBorn.cbArm_haar_bound
#print axioms PEPSProofs.ReadoutBorn.cbRoot_scalar_ratio
#print axioms PEPSProofs.ReadoutBorn.cbRoot_matrix_ratio
#print axioms PEPSProofs.ReadoutBorn.cbWhite_charge_scale
#print axioms PEPSProofs.ReadoutBorn.cbRoot_product_ratio
#print axioms PEPSProofs.ReadoutBorn.cbRoot_layout_price
#print axioms PEPSProofs.ReadoutBorn.cbArm_stop_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbWhite_layout_bound
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_projection
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_joint
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_steps_of_moments
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_moments
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_ward
#print axioms PEPSProofs.ReadoutBorn.cbWhite_comparison_of_layout
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_layout
#print axioms PEPSProofs.ReadoutBorn.cbLayout_of_orders
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_orders
#print axioms PEPSProofs.ReadoutBorn.cbLayout_verified
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_witnesses_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_witnesses
#print axioms PEPSProofs.ReadoutBorn.checkerboard_detached_charge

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
    (``PEPSProofs.ReadoutBorn.checkerboard_white_detached_le, ``PEPSProofs.ReadoutBorn.checkerboard_starting_factor),
    (``PEPSProofs.ReadoutBorn.checkerboard_white_detached_le, ``PEPSProofs.ReadoutBorn.checkerboard_detached_factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices, ``PEPSProofs.ReadoutBorn.checkerboard_starting_white_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices, ``PEPSProofs.ReadoutBorn.checkerboard_white_detached_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices, ``PEPSProofs.ReadoutBorn.checkerboard_starting_factor),
    (``PEPSProofs.ReadoutBorn.cbStart_price, ``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices),
    (``PEPSProofs.ReadoutBorn.cbStart_price_le, ``PEPSProofs.ReadoutBorn.cbStart_price),
    (``PEPSProofs.ReadoutBorn.cbStart_price_le, ``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices),
    (``PEPSProofs.ReadoutBorn.cbStart_single_price, ``PEPSProofs.ReadoutBorn.CheckerboardStartingEndpoint.six_prices),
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
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed, ``PEPSProofs.ReadoutBorn.checkerboard_detached_fixed_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_step, ``PEPSProofs.ReadoutBorn.checkerboard_detached_step_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_prescribed, ``PEPSProofs.ReadoutBorn.checkerboard_detached_prescribed_rows),
    (``PEPSProofs.ReadoutBorn.cbGeneration_prices_nonneg, ``PEPSProofs.ReadoutBorn.cbMixed_haar_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_black_prices, ``PEPSProofs.ReadoutBorn.checkerboard_unmeasured_black_prices),
    (``PEPSProofs.ReadoutBorn.cbGeneration_black_prices, ``PEPSProofs.ReadoutBorn.cbGeneration_prices_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.checkerboard_selected_squares),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.checkerboard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.checkerboard_scalar_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.checkerboard_rates_le),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.cbGeneration_prices_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.cbGeneration_white_cross),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.cbGeneration_black_prices),
    (``PEPSProofs.ReadoutBorn.cbGeneration_mixed, ``PEPSProofs.ReadoutBorn.cbGeneration_triangle),
    (``PEPSProofs.ReadoutBorn.cbGeneration_scale, ``PEPSProofs.ReadoutBorn.cbGeneration_charge_scale),
    (``PEPSProofs.ReadoutBorn.cbGeneration_charge_nonneg, ``PEPSProofs.ReadoutBorn.cbGeneration_prices_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_step_nonneg, ``PEPSProofs.ReadoutBorn.cbGeneration_charge_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_step_nonneg, ``PEPSProofs.ReadoutBorn.cbWard_spectator_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_torus, ``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows),
    (``PEPSProofs.ReadoutBorn.cbGeneration_torus, ``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows),
    (``PEPSProofs.ReadoutBorn.cbGeneration_torus, ``PEPSProofs.ReadoutBorn.checkerboard_input_six_rows),
    (``PEPSProofs.ReadoutBorn.cbGeneration_torus, ``PEPSProofs.ReadoutBorn.cbGeneration_mixed),
    (``PEPSProofs.ReadoutBorn.cbGeneration_update_nonneg, ``PEPSProofs.ReadoutBorn.cbGeneration_step_nonneg),
    (``PEPSProofs.ReadoutBorn.cbGeneration_update_scale, ``PEPSProofs.ReadoutBorn.cbGeneration_scale),
    (``PEPSProofs.ReadoutBorn.cbGeneration_update_scale, ``PEPSProofs.ReadoutBorn.cbGeneration_congr),
    (``PEPSProofs.ReadoutBorn.cbGeneration_raw_update, ``PEPSProofs.ReadoutBorn.checkerboard_detached_step_rows),
    (``PEPSProofs.ReadoutBorn.cbGeneration_raw_update, ``PEPSProofs.ReadoutBorn.cbGeneration_torus),
    (``PEPSProofs.ReadoutBorn.cbArmBorn_update, ``PEPSProofs.ReadoutBorn.cbGeneration_raw_update),
    (``PEPSProofs.ReadoutBorn.cbGeneration_margin, ``PEPSProofs.ReadoutBorn.cbGeneration_update_scale),
    (``PEPSProofs.ReadoutBorn.cbGeneration_margin, ``PEPSProofs.ReadoutBorn.cbGeneration_update_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_cost_step, ``PEPSProofs.ReadoutBorn.cbGeneration_margin),
    (``PEPSProofs.ReadoutBorn.cbArm_branch, ``PEPSProofs.ReadoutBorn.cbArm_white),
    (``PEPSProofs.ReadoutBorn.cbArm_branch_bound, ``PEPSProofs.ReadoutBorn.cbArm_branch),
    (``PEPSProofs.ReadoutBorn.cbArm_branch_bound, ``PEPSProofs.ReadoutBorn.cbArm_tree_bound),
    (``PEPSProofs.ReadoutBorn.cbArm_branch_bound, ``PEPSProofs.ReadoutBorn.cbArm_cost_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_branch_bound, ``PEPSProofs.ReadoutBorn.cbArm_cost_step),
    (``PEPSProofs.ReadoutBorn.cbArm_branch_bound, ``PEPSProofs.ReadoutBorn.cbArm_card),
    (``PEPSProofs.ReadoutBorn.cbWhite_mono, ``PEPSProofs.ReadoutBorn.cbGeneration_prices_nonneg),
    (``PEPSProofs.ReadoutBorn.cbWhite_matrix_bound, ``PEPSProofs.ReadoutBorn.cbArm_branch_bound),
    (``PEPSProofs.ReadoutBorn.cbWhite_input_nonneg, ``PEPSProofs.ReadoutBorn.cbArm_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbWhite_torus, ``PEPSProofs.ReadoutBorn.cbGeneration_margin),
    (``PEPSProofs.ReadoutBorn.cbWhite_torus, ``PEPSProofs.ReadoutBorn.cbArm_white),
    (``PEPSProofs.ReadoutBorn.cbWhite_torus, ``PEPSProofs.ReadoutBorn.cbWhite_mono),
    (``PEPSProofs.ReadoutBorn.cbWhite_torus, ``PEPSProofs.ReadoutBorn.cbWhite_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbWhite_torus, ``PEPSProofs.ReadoutBorn.cbWard_spectator_nonneg),
    (``PEPSProofs.ReadoutBorn.cbWhite_torus, ``PEPSProofs.ReadoutBorn.cbWhite_matrix_bound),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_product, ``PEPSProofs.ReadoutBorn.cbArm_matrix_initial),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_product, ``PEPSProofs.ReadoutBorn.cbArm_white),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_product, ``PEPSProofs.ReadoutBorn.cbArm_terminal),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_product, ``PEPSProofs.ReadoutBorn.cbArm_card),
    (``PEPSProofs.ReadoutBorn.cbArm_old_endpoint, ``PEPSProofs.ReadoutBorn.cbArm_white),
    (``PEPSProofs.ReadoutBorn.cbArm_old_endpoint, ``PEPSProofs.ReadoutBorn.cbArm_branch),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_old, ``PEPSProofs.ReadoutBorn.cbArm_old_endpoint),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_old, ``PEPSProofs.ReadoutBorn.cbArm_old_matrix),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_old, ``PEPSProofs.ReadoutBorn.cbArm_torus_product),
    (``PEPSProofs.ReadoutBorn.cbArm_source_chart, ``PEPSProofs.ReadoutBorn.cbArm_shape_rotation),
    (``PEPSProofs.ReadoutBorn.cbArm_star_child, ``PEPSProofs.ReadoutBorn.cbArm_card),
    (``PEPSProofs.ReadoutBorn.cbArm_star_child, ``PEPSProofs.ReadoutBorn.CheckerboardStar.starTorus_neighbors_classify),
    (``PEPSProofs.ReadoutBorn.cbArm_star_child, ``PEPSProofs.ReadoutBorn.cbArm_source_chart),
    (``PEPSProofs.ReadoutBorn.cbWhite_scalar_source, ``PEPSProofs.ReadoutBorn.cbArm_traced_le),
    (``PEPSProofs.ReadoutBorn.cbWhite_scalar_source, ``PEPSProofs.ReadoutBorn.cbWard_spectator_nonneg),
    (``PEPSProofs.ReadoutBorn.cbWhite_scalar_source, ``PEPSProofs.ReadoutBorn.cbArm_error_empty),
    (``PEPSProofs.ReadoutBorn.cbWhite_scalar_source, ``PEPSProofs.ReadoutBorn.cbArm_star_child),
    (``PEPSProofs.ReadoutBorn.cbWhite_scalar_source, ``PEPSProofs.ReadoutBorn.cbArm_white),
    (``PEPSProofs.ReadoutBorn.cbArm_black_source, ``PEPSProofs.ReadoutBorn.cbArm_branch),
    (``PEPSProofs.ReadoutBorn.cbArm_black_source, ``PEPSProofs.ReadoutBorn.cbArm_card),
    (``PEPSProofs.ReadoutBorn.cbArm_black_source, ``PEPSProofs.ReadoutBorn.cbArm_star_child),
    (``PEPSProofs.ReadoutBorn.cbArm_black_source, ``PEPSProofs.ReadoutBorn.cbArm_remaining),
    (``PEPSProofs.ReadoutBorn.cbArm_input_eq_traced, ``PEPSProofs.ReadoutBorn.cbArm_no_spectators),
    (``PEPSProofs.ReadoutBorn.cbArm_traced_le, ``PEPSProofs.ReadoutBorn.cbArm_input_sum),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_branch),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_remaining),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_fresh),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_traced_le),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_error_empty),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_terminal),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_card),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_black_traced),
    (``PEPSProofs.ReadoutBorn.cbArm_input_white, ``PEPSProofs.ReadoutBorn.cbArm_white),
    (``PEPSProofs.ReadoutBorn.cbArm_last_white, ``PEPSProofs.ReadoutBorn.cbArm_branch),
    (``PEPSProofs.ReadoutBorn.cbArm_last_white, ``PEPSProofs.ReadoutBorn.cbArm_input_eq_traced),
    (``PEPSProofs.ReadoutBorn.cbArm_last_white, ``PEPSProofs.ReadoutBorn.cbArm_input_white),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_rate_nonneg, ``PEPSProofs.ReadoutBorn.cbGeneration_prices_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_local, ``PEPSProofs.ReadoutBorn.cbArm_scalar_rate_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_local, ``PEPSProofs.ReadoutBorn.cbWard_spectator_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_local, ``PEPSProofs.ReadoutBorn.cbArm_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_local, ``PEPSProofs.ReadoutBorn.cbArm_fresh),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_local, ``PEPSProofs.ReadoutBorn.cbArm_profile),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_pick_eq),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_white),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_base_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_scalar_rate_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_source_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_scalar_local),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_terminal),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_card),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_black_traced),
    (``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix, ``PEPSProofs.ReadoutBorn.cbArm_black_source),
    (``PEPSProofs.ReadoutBorn.cbArm_schedule_live, ``PEPSProofs.ReadoutBorn.cbArm_schedule_card),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_scalar, ``PEPSProofs.ReadoutBorn.cbArm_schedule_live),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_scalar, ``PEPSProofs.ReadoutBorn.cbArm_scalar_prefix),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_scalar, ``PEPSProofs.ReadoutBorn.cbArm_pick_eq),
    (``PEPSProofs.ReadoutBorn.cbArm_singleton_start, ``PEPSProofs.ReadoutBorn.cbArm_no_spectators),
    (``PEPSProofs.ReadoutBorn.cbArm_singleton_empty, ``PEPSProofs.ReadoutBorn.cbArm_singleton_start),
    (``PEPSProofs.ReadoutBorn.cbArm_singleton_empty, ``PEPSProofs.ReadoutBorn.cbArm_branch),
    (``PEPSProofs.ReadoutBorn.cbArm_singleton_empty, ``PEPSProofs.ReadoutBorn.cbArm_cost_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_singleton_empty, ``PEPSProofs.ReadoutBorn.cbArm_error_empty),
    (``PEPSProofs.ReadoutBorn.cbArm_singleton_prefix, ``PEPSProofs.ReadoutBorn.cbArm_isolated_matrix),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_singleton, ``PEPSProofs.ReadoutBorn.cbArm_singleton_start),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_singleton, ``PEPSProofs.ReadoutBorn.cbArm_singleton_prefix),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_singleton, ``PEPSProofs.ReadoutBorn.cbArm_extra_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_singleton, ``PEPSProofs.ReadoutBorn.cbArm_base_nonneg),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_singleton, ``PEPSProofs.ReadoutBorn.cbArm_torus_product),
    (``PEPSProofs.ReadoutBorn.cbArm_torus_singleton, ``PEPSProofs.ReadoutBorn.cbArm_last_white),
    (``PEPSProofs.ReadoutBorn.cbArm_matrix_price, ``PEPSProofs.ReadoutBorn.cbArm_torus_singleton),
    (``PEPSProofs.ReadoutBorn.cbArm_matrix_price, ``PEPSProofs.ReadoutBorn.cbArm_torus_old),
    (``PEPSProofs.ReadoutBorn.cbArm_price, ``PEPSProofs.ReadoutBorn.cbArm_singleton_empty),
    (``PEPSProofs.ReadoutBorn.cbArm_price, ``PEPSProofs.ReadoutBorn.cbArm_matrix_price),
    (``PEPSProofs.ReadoutBorn.cbArm_price, ``PEPSProofs.ReadoutBorn.cbArm_torus_scalar),
    (``PEPSProofs.ReadoutBorn.cbWhite_product_bound, ``PEPSProofs.ReadoutBorn.cbWhite_torus),
    (``PEPSProofs.ReadoutBorn.cbWhite_product_bound, ``PEPSProofs.ReadoutBorn.cbWhite_mono),
    (``PEPSProofs.ReadoutBorn.cbWhite_product_bound, ``PEPSProofs.ReadoutBorn.cbWhite_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbWhite_product_bound, ``PEPSProofs.ReadoutBorn.cbWhite_matrix_bound),
    (``PEPSProofs.ReadoutBorn.cbWhite_product_bound, ``PEPSProofs.ReadoutBorn.cbWard_spectator_nonneg),
    (``PEPSProofs.ReadoutBorn.cbWhite_product_bound, ``PEPSProofs.ReadoutBorn.cbWhite_scalar_source),
    (``PEPSProofs.ReadoutBorn.cbWhite_product_bound, ``PEPSProofs.ReadoutBorn.cbArm_price),
    (``PEPSProofs.ReadoutBorn.cbArm_haar_product, ``PEPSProofs.ReadoutBorn.cbArm_selected_image),
    (``PEPSProofs.ReadoutBorn.cbArm_haar_bound, ``PEPSProofs.ReadoutBorn.cbArm_spectator_weight),
    (``PEPSProofs.ReadoutBorn.cbArm_haar_bound, ``PEPSProofs.ReadoutBorn.cbArm_haar_product),
    (``PEPSProofs.ReadoutBorn.cbRoot_scalar_ratio, ``PEPSProofs.ReadoutBorn.cbArm_factors_split),
    (``PEPSProofs.ReadoutBorn.cbRoot_scalar_ratio, ``PEPSProofs.ReadoutBorn.cbArm_haar_bound),
    (``PEPSProofs.ReadoutBorn.cbRoot_scalar_ratio, ``PEPSProofs.ReadoutBorn.cbArm_source_nonneg),
    (``PEPSProofs.ReadoutBorn.cbRoot_matrix_ratio, ``PEPSProofs.ReadoutBorn.cbArm_local_price),
    (``PEPSProofs.ReadoutBorn.cbRoot_product_ratio, ``PEPSProofs.ReadoutBorn.cbWhite_charge_scale),
    (``PEPSProofs.ReadoutBorn.cbRoot_product_ratio, ``PEPSProofs.ReadoutBorn.cbArm_spectator_pos),
    (``PEPSProofs.ReadoutBorn.cbRoot_product_ratio, ``PEPSProofs.ReadoutBorn.cbWhite_mono),
    (``PEPSProofs.ReadoutBorn.cbRoot_product_ratio, ``PEPSProofs.ReadoutBorn.cbRoot_matrix_ratio),
    (``PEPSProofs.ReadoutBorn.cbRoot_product_ratio, ``PEPSProofs.ReadoutBorn.cbRoot_scalar_ratio),
    (``PEPSProofs.ReadoutBorn.cbRoot_product_ratio, ``PEPSProofs.ReadoutBorn.cbWard_spectator_nonneg),
    (``PEPSProofs.ReadoutBorn.cbRoot_product_ratio, ``PEPSProofs.ReadoutBorn.cbArm_source_nonneg),
    (``PEPSProofs.ReadoutBorn.cbRoot_layout_price, ``PEPSProofs.ReadoutBorn.cbRoot_product_ratio),
    (``PEPSProofs.ReadoutBorn.cbRoot_layout_price, ``PEPSProofs.ReadoutBorn.cbArm_root_price),
    (``PEPSProofs.ReadoutBorn.cbRoot_layout_price, ``PEPSProofs.ReadoutBorn.cbWhite_charge_scale),
    (``PEPSProofs.ReadoutBorn.cbArm_stop_nonneg, ``PEPSProofs.ReadoutBorn.cbArm_root_price),
    (``PEPSProofs.ReadoutBorn.cbArm_stop_nonneg, ``PEPSProofs.ReadoutBorn.cbArm_spectator_pos),
    (``PEPSProofs.ReadoutBorn.cbWhite_layout_bound, ``PEPSProofs.ReadoutBorn.cbWhite_product_bound),
    (``PEPSProofs.ReadoutBorn.cbWhite_layout_bound, ``PEPSProofs.ReadoutBorn.cbRoot_layout_price),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_projection, ``PEPSProofs.ReadoutBorn.checkerboard_root_all_white),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_projection, ``PEPSProofs.ReadoutBorn.checkerboard_all_white_price),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_projection, ``PEPSProofs.ReadoutBorn.CheckerboardStar.starTorus_margin_decay),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_projection, ``PEPSProofs.ReadoutBorn.checkerboard_starting_haar_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_projection, ``PEPSProofs.ReadoutBorn.checkerboard_detached_charge),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_projection, ``PEPSProofs.ReadoutBorn.checkerboard_root_margin),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint, ``PEPSProofs.ReadoutBorn.checkerboard_joint_of_successor_means),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint, ``PEPSProofs.ReadoutBorn.checkerboard_six_projection),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_steps_of_moments, ``PEPSProofs.ReadoutBorn.checkerboard_torus_signed_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_steps_of_moments, ``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_moments, ``PEPSProofs.ReadoutBorn.checkerboard_six_joint),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_moments, ``PEPSProofs.ReadoutBorn.checkerboard_six_steps_of_moments),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_ward, ``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_moments),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_ward, ``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows),
    (``PEPSProofs.ReadoutBorn.cbWhite_comparison_of_layout, ``PEPSProofs.ReadoutBorn.cbWhite_layout_bound),
    (``PEPSProofs.ReadoutBorn.cbWhite_comparison_of_layout, ``PEPSProofs.ReadoutBorn.cbArmBorn_update),
    (``PEPSProofs.ReadoutBorn.cbWhite_comparison_of_layout, ``PEPSProofs.ReadoutBorn.cbArm_stop_nonneg),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_layout, ``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_ward),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_layout, ``PEPSProofs.ReadoutBorn.cbWhite_comparison_of_layout),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_orders, ``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_layout),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_orders, ``PEPSProofs.ReadoutBorn.cbLayout_of_orders),
    (``PEPSProofs.ReadoutBorn.cbLayout_verified, ``PEPSProofs.ReadoutBorn.cbLayout_of_orders),
    (``PEPSProofs.ReadoutBorn.cbLayout_verified, ``PEPSProofs.ReadoutBorn.cbTable_orders),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_witnesses_rows, ``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_layout),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_witnesses_rows, ``PEPSProofs.ReadoutBorn.cbLayout_verified),
    (``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_witnesses, ``PEPSProofs.ReadoutBorn.checkerboard_six_joint_of_witnesses_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_detached_charge, ``PEPSProofs.ReadoutBorn.checkerboard_detached_step_rows)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 6 sampling"
