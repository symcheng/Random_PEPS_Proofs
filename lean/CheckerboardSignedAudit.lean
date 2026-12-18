import PEPSProofs.CheckerboardSignedMoment
import Lean

#print axioms PEPSProofs.ReadoutBorn.checkerboard_input_six_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_input_six
#print axioms PEPSProofs.ReadoutBorn.checkerboard_scalar_input_nonneg
#print axioms PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments
#print axioms PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature
#print axioms PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_torus_signed_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_torus_mixed
#print axioms PEPSProofs.ReadoutBorn.checkerboard_torus_signed
#print axioms PEPSProofs.ReadoutBorn.cbSigned_haar_row
#print axioms PEPSProofs.ReadoutBorn.cbSigned_spectator_endpoint
#print axioms PEPSProofs.ReadoutBorn.cbSigned_spectator_product
#print axioms PEPSProofs.ReadoutBorn.cbSigned_spectator_le
#print axioms PEPSProofs.ReadoutBorn.cbSigned_gamma_eq
#print axioms PEPSProofs.ReadoutBorn.cbSigned_scalar_energy
#print axioms PEPSProofs.ReadoutBorn.cbSigned_projection_energy
#print axioms PEPSProofs.ReadoutBorn.cbSigned_bath_le
#print axioms PEPSProofs.ReadoutBorn.cbSigned_rows_le
#print axioms PEPSProofs.ReadoutBorn.cbSigned_haar_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbSigned_factor_le
#print axioms PEPSProofs.ReadoutBorn.cbSigned_gamma_le
#print axioms PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate
#print axioms PEPSProofs.ReadoutBorn.cbSigned_graph_rate
#print axioms PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior
#print axioms PEPSProofs.ReadoutBorn.cbSigned_joint_born
#print axioms PEPSProofs.ReadoutBorn.cbSigned_joint_reference
#print axioms PEPSProofs.ReadoutBorn.cbSigned_draw_measurable
#print axioms PEPSProofs.ReadoutBorn.cbSigned_center_score
#print axioms PEPSProofs.ReadoutBorn.cbSigned_draw_mean
#print axioms PEPSProofs.ReadoutBorn.cbSigned_haar_eq
#print axioms PEPSProofs.ReadoutBorn.cbSigned_joint_measurable
#print axioms PEPSProofs.ReadoutBorn.cbSigned_joint_mean
#print axioms PEPSProofs.ReadoutBorn.cbSigned_weight_cross
#print axioms PEPSProofs.ReadoutBorn.cbSigned_joint_bound
#print axioms PEPSProofs.ReadoutBorn.cbSigned_grouped_trace
#print axioms PEPSProofs.ReadoutBorn.cbSigned_transport
#print axioms PEPSProofs.ReadoutBorn.cbSigned_energy_transport
#print axioms PEPSProofs.ReadoutBorn.cbSigned_energy_measurable
#print axioms PEPSProofs.ReadoutBorn.cbSigned_project_measurable
#print axioms PEPSProofs.ReadoutBorn.cbSigned_cross_transport
#print axioms PEPSProofs.ReadoutBorn.cbSigned_cross_resample
#print axioms PEPSProofs.ReadoutBorn.cbSigned_pull_integral
#print axioms PEPSProofs.ReadoutBorn.cbSigned_preserving_average
#print axioms PEPSProofs.ReadoutBorn.cbSigned_nested_average
#print axioms PEPSProofs.ReadoutBorn.cbSigned_joint_integral
#print axioms PEPSProofs.ReadoutBorn.cbSigned_energy_integral
#print axioms PEPSProofs.ReadoutBorn.cbSigned_cross_integral
#print axioms PEPSProofs.ReadoutBorn.cbSigned_pencil_of_sqrt
#print axioms PEPSProofs.ReadoutBorn.cbSigned_integrate_pencil
#print axioms PEPSProofs.ReadoutBorn.cbSigned_history_pencil
#print axioms PEPSProofs.ReadoutBorn.cbSigned_pencil_bound
#print axioms PEPSProofs.ReadoutBorn.cbSigned_rate_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil
#print axioms PEPSProofs.ReadoutBorn.cbSigned_one_history
#print axioms PEPSProofs.ReadoutBorn.cbSigned_moment
#print axioms PEPSProofs.ReadoutBorn.cbSigned_ward_moments
#print axioms PEPSProofs.ReadoutBorn.cbSigned_torus_moments
#print axioms PEPSProofs.ReadoutBorn.cbSigned_three_rows
#print axioms PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows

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
    (``PEPSProofs.ReadoutBorn.checkerboard_input_six_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_mean),
    (``PEPSProofs.ReadoutBorn.checkerboard_input_six, ``PEPSProofs.ReadoutBorn.checkerboard_input_six_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_scalar_input_nonneg, ``PEPSProofs.ReadoutBorn.checkerboard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows, ``PEPSProofs.ReadoutBorn.checkerboard_selected_squares),
    (``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows, ``PEPSProofs.ReadoutBorn.checkerboard_scalar_input_nonneg),
    (``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows, ``PEPSProofs.ReadoutBorn.checkerboard_rates_le),
    (``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows, ``PEPSProofs.ReadoutBorn.checkerboard_cross_min),
    (``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows, ``PEPSProofs.ReadoutBorn.checkerboard_unmeasured_black_total),
    (``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments, ``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows, ``PEPSProofs.ReadoutBorn.checkerboard_physical_prices),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows, ``PEPSProofs.ReadoutBorn.checkerboard_local_mean_total),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_mean_no_spectators),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature, ``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_mean_no_spectators),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_empty_row_comparison),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_mixed_of_moments_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_six_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_signed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_signed_of_curvature_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_signed_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_six_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed, ``PEPSProofs.ReadoutBorn.checkerboard_torus_mixed_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_torus_signed, ``PEPSProofs.ReadoutBorn.checkerboard_torus_signed_rows),
    (``PEPSProofs.ReadoutBorn.cbSigned_spectator_endpoint, ``PEPSProofs.ReadoutBorn.checkerboard_starting_factor),
    (``PEPSProofs.ReadoutBorn.cbSigned_spectator_endpoint, ``PEPSProofs.ReadoutBorn.checkerboard_starting_white_price),
    (``PEPSProofs.ReadoutBorn.cbSigned_spectator_product, ``PEPSProofs.ReadoutBorn.cbSigned_spectator_endpoint),
    (``PEPSProofs.ReadoutBorn.cbSigned_spectator_le, ``PEPSProofs.ReadoutBorn.cbSigned_spectator_product),
    (``PEPSProofs.ReadoutBorn.cbSigned_spectator_le, ``PEPSProofs.ReadoutBorn.cbSigned_haar_row),
    (``PEPSProofs.ReadoutBorn.cbSigned_rows_le, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_rows_le, ``PEPSProofs.ReadoutBorn.cbSigned_bath_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_factor_le, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_factor_le, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_factor_le, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_factor_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_gamma_le, ``PEPSProofs.ReadoutBorn.cbSigned_gamma_eq),
    (``PEPSProofs.ReadoutBorn.cbSigned_gamma_le, ``PEPSProofs.ReadoutBorn.cbMixed_inverse_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate, ``PEPSProofs.ReadoutBorn.cbSigned_rows_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate, ``PEPSProofs.ReadoutBorn.cbSigned_gamma_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate, ``PEPSProofs.ReadoutBorn.cbSigned_gamma_eq),
    (``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate, ``PEPSProofs.ReadoutBorn.cbSigned_factor_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate, ``PEPSProofs.ReadoutBorn.cbSigned_bath_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_graph_rate, ``PEPSProofs.ReadoutBorn.cbSigned_scalar_energy),
    (``PEPSProofs.ReadoutBorn.cbSigned_graph_rate, ``PEPSProofs.ReadoutBorn.cbSigned_projection_energy),
    (``PEPSProofs.ReadoutBorn.cbSigned_graph_rate, ``PEPSProofs.ReadoutBorn.cbSigned_ordinary_rate),
    (``PEPSProofs.ReadoutBorn.cbSigned_graph_rate, ``PEPSProofs.ReadoutBorn.cbSigned_spectator_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior, ``PEPSProofs.ReadoutBorn.cbSigned_graph_rate),
    (``PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior, ``PEPSProofs.ReadoutBorn.cbSigned_rows_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior, ``PEPSProofs.ReadoutBorn.cbSigned_haar_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior, ``PEPSProofs.ReadoutBorn.cbSigned_unmeasured),
    (``PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior, ``PEPSProofs.ReadoutBorn.cbSigned_measured),
    (``PEPSProofs.ReadoutBorn.cbSigned_draw_measurable, ``PEPSProofs.ReadoutBorn.cbSigned_rect_measurable),
    (``PEPSProofs.ReadoutBorn.cbSigned_draw_measurable, ``PEPSProofs.ReadoutBorn.cbSigned_joint_born),
    (``PEPSProofs.ReadoutBorn.cbSigned_draw_measurable, ``PEPSProofs.ReadoutBorn.cbSigned_joint_reference),
    (``PEPSProofs.ReadoutBorn.cbSigned_center_score, ``PEPSProofs.ReadoutBorn.cbCurve_probe),
    (``PEPSProofs.ReadoutBorn.cbSigned_draw_mean, ``PEPSProofs.ReadoutBorn.cbSigned_draw_measurable),
    (``PEPSProofs.ReadoutBorn.cbSigned_draw_mean, ``PEPSProofs.ReadoutBorn.cbSigned_center_score),
    (``PEPSProofs.ReadoutBorn.cbSigned_draw_mean, ``PEPSProofs.ReadoutBorn.cbSigned_root_average),
    (``PEPSProofs.ReadoutBorn.cbSigned_draw_mean, ``PEPSProofs.ReadoutBorn.cbSigned_rotated_density),
    (``PEPSProofs.ReadoutBorn.cbSigned_haar_eq, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_measurable, ``PEPSProofs.ReadoutBorn.cbSigned_draw_measurable),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_mean, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_mean, ``PEPSProofs.ReadoutBorn.cbSigned_draw_mean),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_mean, ``PEPSProofs.ReadoutBorn.cbCurve_site_slice_rotation),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_mean, ``PEPSProofs.ReadoutBorn.cbCurve_site_full_rotation),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_bound, ``PEPSProofs.ReadoutBorn.cbSigned_fixed_exterior),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_bound, ``PEPSProofs.ReadoutBorn.cbSigned_joint_mean),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_bound, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_bound, ``PEPSProofs.ReadoutBorn.cbSigned_bath_le),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_bound, ``PEPSProofs.ReadoutBorn.cbSigned_weight_cross),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_bound, ``PEPSProofs.ReadoutBorn.cbSigned_haar_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_transport, ``PEPSProofs.ReadoutBorn.cbSigned_grouped_trace),
    (``PEPSProofs.ReadoutBorn.cbSigned_project_measurable, ``PEPSProofs.ReadoutBorn.cbSigned_energy_measurable),
    (``PEPSProofs.ReadoutBorn.cbSigned_project_measurable, ``PEPSProofs.ReadoutBorn.cbSigned_joint_born),
    (``PEPSProofs.ReadoutBorn.cbSigned_cross_transport, ``PEPSProofs.ReadoutBorn.checkerboard_cross_graph),
    (``PEPSProofs.ReadoutBorn.cbSigned_cross_resample, ``PEPSProofs.ReadoutBorn.cbWard_replace_root),
    (``PEPSProofs.ReadoutBorn.cbSigned_cross_resample, ``PEPSProofs.ReadoutBorn.cbSigned_cross_transport),
    (``PEPSProofs.ReadoutBorn.cbSigned_cross_resample, ``PEPSProofs.ReadoutBorn.cbWard_replace_born),
    (``PEPSProofs.ReadoutBorn.cbSigned_cross_resample, ``PEPSProofs.ReadoutBorn.cbWard_replace_defect),
    (``PEPSProofs.ReadoutBorn.cbSigned_cross_resample, ``PEPSProofs.ReadoutBorn.cbWard_replace_off),
    (``PEPSProofs.ReadoutBorn.cbSigned_preserving_average, ``PEPSProofs.ReadoutBorn.cbSigned_pull_integral),
    (``PEPSProofs.ReadoutBorn.cbSigned_nested_average, ``PEPSProofs.ReadoutBorn.cbSigned_preserving_average),
    (``PEPSProofs.ReadoutBorn.cbSigned_nested_average, ``PEPSProofs.ReadoutBorn.cbSigned_pull_integral),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.checkerboard_cross_integrable),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.checkerboard_matrix_integrable),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.checkerboard_scalar_integrable),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.checkerboard_local_total),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.cbSigned_nested_average),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.cbSigned_joint_measurable),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.cbSigned_transport),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.cbWard_replace_preserving),
    (``PEPSProofs.ReadoutBorn.cbSigned_joint_integral, ``PEPSProofs.ReadoutBorn.cbSigned_cross_resample),
    (``PEPSProofs.ReadoutBorn.cbSigned_energy_integral, ``PEPSProofs.ReadoutBorn.checkerboard_input_weighted),
    (``PEPSProofs.ReadoutBorn.cbSigned_energy_integral, ``PEPSProofs.ReadoutBorn.cbSigned_preserving_average),
    (``PEPSProofs.ReadoutBorn.cbSigned_energy_integral, ``PEPSProofs.ReadoutBorn.cbSigned_project_measurable),
    (``PEPSProofs.ReadoutBorn.cbSigned_energy_integral, ``PEPSProofs.ReadoutBorn.cbSigned_transport),
    (``PEPSProofs.ReadoutBorn.cbSigned_energy_integral, ``PEPSProofs.ReadoutBorn.cbSigned_energy_transport),
    (``PEPSProofs.ReadoutBorn.cbSigned_cross_integral, ``PEPSProofs.ReadoutBorn.cbSigned_joint_integral),
    (``PEPSProofs.ReadoutBorn.cbSigned_rate_nonneg, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbSigned_rate_nonneg, ``PEPSProofs.ReadoutBorn.cbMixed_haar_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil, ``PEPSProofs.ReadoutBorn.cbSigned_joint_integral),
    (``PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil, ``PEPSProofs.ReadoutBorn.cbSigned_pencil_of_sqrt),
    (``PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil, ``PEPSProofs.ReadoutBorn.cbWard_spectator_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil, ``PEPSProofs.ReadoutBorn.cbWard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil, ``PEPSProofs.ReadoutBorn.cbSigned_rate_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil, ``PEPSProofs.ReadoutBorn.cbSigned_joint_bound),
    (``PEPSProofs.ReadoutBorn.cbSigned_one_history, ``PEPSProofs.ReadoutBorn.cbSigned_energy_integral),
    (``PEPSProofs.ReadoutBorn.cbSigned_one_history, ``PEPSProofs.ReadoutBorn.cbSigned_cross_integral),
    (``PEPSProofs.ReadoutBorn.cbSigned_one_history, ``PEPSProofs.ReadoutBorn.checkerboard_input_weighted),
    (``PEPSProofs.ReadoutBorn.cbSigned_one_history, ``PEPSProofs.ReadoutBorn.cbSigned_integrate_pencil),
    (``PEPSProofs.ReadoutBorn.cbSigned_one_history, ``PEPSProofs.ReadoutBorn.cbSigned_exterior_pencil),
    (``PEPSProofs.ReadoutBorn.cbSigned_moment, ``PEPSProofs.ReadoutBorn.cbSigned_history_pencil),
    (``PEPSProofs.ReadoutBorn.cbSigned_moment, ``PEPSProofs.ReadoutBorn.cbSigned_one_history),
    (``PEPSProofs.ReadoutBorn.cbSigned_moment, ``PEPSProofs.ReadoutBorn.cbSigned_pencil_bound),
    (``PEPSProofs.ReadoutBorn.cbSigned_moment, ``PEPSProofs.ReadoutBorn.cbSigned_rate_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_ward_moments, ``PEPSProofs.ReadoutBorn.cbSigned_moment),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments, ``PEPSProofs.ReadoutBorn.cbWard_torus_moments),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments, ``PEPSProofs.ReadoutBorn.cbSigned_ward_moments),
    (``PEPSProofs.ReadoutBorn.cbSigned_three_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_three_rows, ``PEPSProofs.ReadoutBorn.checkerboard_scalar_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows, ``PEPSProofs.ReadoutBorn.cbSigned_torus_moments),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows, ``PEPSProofs.ReadoutBorn.cbSigned_three_rows),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows, ``PEPSProofs.ReadoutBorn.cbCurve_singleton_rows),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows, ``PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_rows),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_rows),
    (``PEPSProofs.ReadoutBorn.cbSigned_torus_moments_rows, ``PEPSProofs.ReadoutBorn.cbSigned_ward_moments),
    (``PEPSProofs.ReadoutBorn.cbSigned_three_rows, ``PEPSProofs.ReadoutBorn.HigherWard.measured_three)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for signed and mixed torus estimates"
