import PEPSProofs.CheckerboardCurveAllRows
import PEPSProofs.CheckerboardSignedMixedSample
import Lean

#print axioms PEPSProofs.ReadoutBorn.HigherWard.curve_inverse_le
#print axioms PEPSProofs.ReadoutBorn.HigherWard.curve_row_bounds
#print axioms PEPSProofs.ReadoutBorn.HigherWard.first_row
#print axioms PEPSProofs.ReadoutBorn.HigherWard.curve_affine
#print axioms PEPSProofs.ReadoutBorn.HigherWard.curve_first_moments
#print axioms PEPSProofs.ReadoutBorn.HigherWard.curve_mixed
#print axioms PEPSProofs.ReadoutBorn.cbCurve_series_bound
#print axioms PEPSProofs.ReadoutBorn.cbCurve_purity
#print axioms PEPSProofs.ReadoutBorn.cbCurve_monomial
#print axioms PEPSProofs.ReadoutBorn.cbCurve_path_sq
#print axioms PEPSProofs.ReadoutBorn.measurable_cbCurvePath
#print axioms PEPSProofs.ReadoutBorn.HigherWard.gaussian_moments
#print axioms PEPSProofs.ReadoutBorn.HigherWard.graph_curve
#print axioms PEPSProofs.ReadoutBorn.cbCurve_graph_bound
#print axioms PEPSProofs.ReadoutBorn.cbCurve_gamma
#print axioms PEPSProofs.ReadoutBorn.cbCurve_slice_bound
#print axioms PEPSProofs.ReadoutBorn.cbCurve_local_mean
#print axioms PEPSProofs.ReadoutBorn.cbCurve_curvature
#print axioms PEPSProofs.ReadoutBorn.HigherWard.rowZ_antitone
#print axioms PEPSProofs.ReadoutBorn.HigherWard.six_tilt
#print axioms PEPSProofs.ReadoutBorn.HigherWard.selected_price
#print axioms PEPSProofs.ReadoutBorn.HigherWard.block_price
#print axioms PEPSProofs.ReadoutBorn.HigherWard.reference_price
#print axioms PEPSProofs.ReadoutBorn.HigherWard.resample_curve
#print axioms PEPSProofs.ReadoutBorn.HigherWard.measured_singleton
#print axioms PEPSProofs.ReadoutBorn.cbCurve_half_eq
#print axioms PEPSProofs.ReadoutBorn.cbCurve_local_of_bound_rows
#print axioms PEPSProofs.ReadoutBorn.cbCurve_local_of_bound
#print axioms PEPSProofs.ReadoutBorn.cbCurve_half_rows
#print axioms PEPSProofs.ReadoutBorn.cbCurve_numerator
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_rows
#print axioms PEPSProofs.ReadoutBorn.cbCurve_pull_rows
#print axioms PEPSProofs.ReadoutBorn.cbCurve_block_price
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_bound
#print axioms PEPSProofs.ReadoutBorn.cbCurve_resample
#print axioms PEPSProofs.ReadoutBorn.cbCurve_ordinary_curvature
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_site
#print axioms PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows
#print axioms PEPSProofs.ReadoutBorn.cbCurve_ordinary_bound
#print axioms PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample
#print axioms PEPSProofs.ReadoutBorn.cbCurve_measured_site
#print axioms PEPSProofs.ReadoutBorn.cbCurve_full_site
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_average
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_score
#print axioms PEPSProofs.ReadoutBorn.cbCurve_half_score
#print axioms PEPSProofs.ReadoutBorn.cbCurve_measured
#print axioms PEPSProofs.ReadoutBorn.cbCurve_unmeasured
#print axioms PEPSProofs.ReadoutBorn.cbCurve_fine_integral
#print axioms PEPSProofs.ReadoutBorn.HigherWard.price_antitone
#print axioms PEPSProofs.ReadoutBorn.cbCurve_singleton_rows
#print axioms PEPSProofs.ReadoutBorn.checkerboard_signed_empty_rows
#print axioms PEPSProofs.ReadoutBorn.cbCurve_input_size
#print axioms PEPSProofs.ReadoutBorn.cbCurve_pull_of_price
#print axioms PEPSProofs.ReadoutBorn.cbCurve_block_of_selection
#print axioms PEPSProofs.ReadoutBorn.cbCurve_endpoint_trace
#print axioms PEPSProofs.ReadoutBorn.cbCurve_endpoint_pair
#print axioms PEPSProofs.ReadoutBorn.measurable_cbCurveHalf
#print axioms PEPSProofs.ReadoutBorn.cbCurve_slices_of_trace_one
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_blocks
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_reference
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_full_rotation
#print axioms PEPSProofs.ReadoutBorn.cbCurve_site_slice_rotation
#print axioms PEPSProofs.ReadoutBorn.cbCurve_slice_endpoint
#print axioms PEPSProofs.ReadoutBorn.cbCurve_full_endpoint
#print axioms PEPSProofs.ReadoutBorn.cbCurve_endpoint_energy
#print axioms PEPSProofs.ReadoutBorn.cbCurve_half_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbWard_torus_moments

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
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_row_bounds, ``PEPSProofs.ReadoutBorn.HigherWard.curve_inverse_le),
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_affine, ``PEPSProofs.ReadoutBorn.HigherWard.curve_row_bounds),
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_affine, ``PEPSProofs.ReadoutBorn.HigherWard.first_row),
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_first_moments, ``PEPSProofs.ReadoutBorn.HigherWard.curve_affine),
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_first_moments, ``PEPSProofs.ReadoutBorn.CbCurveBound.mix),
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_mixed, ``PEPSProofs.ReadoutBorn.HigherWard.curve_first_moments),
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_mixed, ``PEPSProofs.ReadoutBorn.cbWard_signal),
    (``PEPSProofs.ReadoutBorn.HigherWard.curve_mixed, ``PEPSProofs.ReadoutBorn.CbCurveBound.mono),
    (``PEPSProofs.ReadoutBorn.cbCurve_series_bound, ``PEPSProofs.ReadoutBorn.cbCurve_row),
    (``PEPSProofs.ReadoutBorn.HigherWard.graph_curve, ``PEPSProofs.ReadoutBorn.HigherWard.gaussian_moments),
    (``PEPSProofs.ReadoutBorn.HigherWard.graph_curve, ``PEPSProofs.ReadoutBorn.HigherWard.curve_mixed),
    (``PEPSProofs.ReadoutBorn.HigherWard.graph_curve, ``PEPSProofs.ReadoutBorn.cbCurve_path_sq),
    (``PEPSProofs.ReadoutBorn.HigherWard.graph_curve, ``PEPSProofs.ReadoutBorn.measurable_cbCurvePath),
    (``PEPSProofs.ReadoutBorn.HigherWard.graph_curve, ``PEPSProofs.ReadoutBorn.checkerboard_input_weighted),
    (``PEPSProofs.ReadoutBorn.cbCurve_graph_bound, ``PEPSProofs.ReadoutBorn.cbCurve_series_bound),
    (``PEPSProofs.ReadoutBorn.cbCurve_slice_bound, ``PEPSProofs.ReadoutBorn.cbCurve_graph_bound),
    (``PEPSProofs.ReadoutBorn.cbCurve_local_mean, ``PEPSProofs.ReadoutBorn.cbCurve_slice_bound),
    (``PEPSProofs.ReadoutBorn.HigherWard.rowZ_antitone, ``one_add_mul_self_le_rpow_one_add),
    (``PEPSProofs.ReadoutBorn.HigherWard.six_tilt, ``PEPSProofs.ReadoutBorn.cbCurve_normalized),
    (``PEPSProofs.ReadoutBorn.HigherWard.six_tilt, ``PEPSProofs.ReadoutBorn.cbCurve_normalized_rows),
    (``PEPSProofs.ReadoutBorn.HigherWard.six_tilt, ``PEPSProofs.ReadoutBorn.cbCurve_radial_six),
    (``PEPSProofs.ReadoutBorn.HigherWard.six_tilt, ``PEPSProofs.ReadoutBorn.cbCurve_envelope),
    (``PEPSProofs.ReadoutBorn.HigherWard.selected_price, ``PEPSProofs.ReadoutBorn.HigherWard.six_tilt),
    (``PEPSProofs.ReadoutBorn.HigherWard.selected_price, ``PEPSProofs.ReadoutBorn.HigherWard.rowZ_antitone),
    (``PEPSProofs.ReadoutBorn.HigherWard.selected_price, ``PEPSProofs.ReadoutBorn.cbCurve_selection_tilt),
    (``PEPSProofs.ReadoutBorn.HigherWard.selected_price, ``PEPSProofs.ReadoutBorn.cbCurve_tilt),
    (``PEPSProofs.ReadoutBorn.HigherWard.selected_price, ``PEPSProofs.ReadoutBorn.cbCurve_repeat),
    (``PEPSProofs.ReadoutBorn.HigherWard.selected_price, ``PEPSProofs.ReadoutBorn.cbCurve_reference_bound),
    (``PEPSProofs.ReadoutBorn.HigherWard.block_price, ``PEPSProofs.ReadoutBorn.cbCurve_block_of_selection),
    (``PEPSProofs.ReadoutBorn.HigherWard.block_price, ``PEPSProofs.ReadoutBorn.HigherWard.selected_price),
    (``PEPSProofs.ReadoutBorn.HigherWard.reference_price, ``PEPSProofs.ReadoutBorn.HigherWard.block_price),
    (``PEPSProofs.ReadoutBorn.HigherWard.reference_price, ``PEPSProofs.ReadoutBorn.closedTracedProbe_eq_closedWeightedProbe),
    (``PEPSProofs.ReadoutBorn.HigherWard.resample_curve, ``PEPSProofs.ReadoutBorn.HigherWard.reference_price),
    (``PEPSProofs.ReadoutBorn.HigherWard.resample_curve, ``PEPSProofs.ReadoutBorn.cbCurve_pull_of_price),
    (``PEPSProofs.ReadoutBorn.HigherWard.resample_curve, ``PEPSProofs.ReadoutBorn.cbCurve_input_size),
    (``PEPSProofs.ReadoutBorn.HigherWard.resample_curve, ``PEPSProofs.ReadoutBorn.cbCurve_site_rows),
    (``PEPSProofs.ReadoutBorn.HigherWard.resample_curve, ``PEPSProofs.ReadoutBorn.cbWard_inputs_ae_rows),
    (``PEPSProofs.ReadoutBorn.HigherWard.resample_curve, ``PEPSProofs.ReadoutBorn.measurable_cbCurveHalf),
    (``PEPSProofs.ReadoutBorn.HigherWard.measured_singleton, ``PEPSProofs.ReadoutBorn.HigherWard.resample_curve),
    (``PEPSProofs.ReadoutBorn.HigherWard.measured_singleton, ``PEPSProofs.ReadoutBorn.HigherWard.graph_curve),
    (``PEPSProofs.ReadoutBorn.HigherWard.measured_singleton, ``PEPSProofs.ReadoutBorn.cbCurve_local_of_bound_rows),
    (``PEPSProofs.ReadoutBorn.HigherWard.measured_singleton, ``PEPSProofs.integral_fresh_site_bound),
    (``PEPSProofs.ReadoutBorn.HigherWard.measured_singleton, ``PEPSProofs.ReadoutBorn.cbWard_replace_preserving),
    (``PEPSProofs.ReadoutBorn.cbCurve_half_eq, ``PEPSProofs.ReadoutBorn.cbWard_trace_positive_rows),
    (``PEPSProofs.ReadoutBorn.cbCurve_local_of_bound_rows, ``PEPSProofs.ReadoutBorn.cbCurve_half_eq),
    (``PEPSProofs.ReadoutBorn.cbCurve_local_of_bound_rows, ``PEPSProofs.ReadoutBorn.cbCurve_mixing),
    (``PEPSProofs.ReadoutBorn.cbCurve_local_of_bound, ``PEPSProofs.ReadoutBorn.cbCurve_local_of_bound_rows),
    (``PEPSProofs.ReadoutBorn.cbCurve_half_rows, ``PEPSProofs.ReadoutBorn.cbCurve_numerator),
    (``PEPSProofs.ReadoutBorn.cbCurve_numerator, ``PEPSProofs.ReadoutBorn.cbCurve_endpoint_trace),
    (``PEPSProofs.ReadoutBorn.cbCurve_numerator, ``PEPSProofs.ReadoutBorn.cbCurve_endpoint_pair),
    (``PEPSProofs.ReadoutBorn.cbCurve_numerator, ``PEPSProofs.ReadoutBorn.cbCurve_bessel),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_rows, ``PEPSProofs.ReadoutBorn.cbCurve_half_rows),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_rows, ``PEPSProofs.ReadoutBorn.cbWard_root_blocks),
    (``PEPSProofs.ReadoutBorn.cbCurve_pull_rows, ``PEPSProofs.ReadoutBorn.cbCurve_pull_of_price),
    (``PEPSProofs.ReadoutBorn.cbCurve_pull_rows, ``PEPSProofs.ReadoutBorn.cbCurve_two_denominators),
    (``PEPSProofs.ReadoutBorn.cbCurve_block_price, ``PEPSProofs.ReadoutBorn.cbCurve_block_of_selection),
    (``PEPSProofs.ReadoutBorn.cbCurve_block_price, ``PEPSProofs.ReadoutBorn.cbCurve_selection_price),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_bound, ``PEPSProofs.ReadoutBorn.cbCurve_resample),
    (``PEPSProofs.ReadoutBorn.cbCurve_resample, ``PEPSProofs.ReadoutBorn.cbCurve_pull_rows),
    (``PEPSProofs.ReadoutBorn.cbCurve_resample, ``PEPSProofs.ReadoutBorn.cbCurve_input_size),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_curvature, ``PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_site, ``PEPSProofs.ReadoutBorn.cbCurve_input_size),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows, ``PEPSProofs.ReadoutBorn.cbCurve_local_of_bound_rows),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows, ``PEPSProofs.ReadoutBorn.cbCurve_ordinary_bound),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_bound, ``PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_bound, ``PEPSProofs.integral_fresh_site_bound),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample, ``PEPSProofs.ReadoutBorn.cbWard_inputs_ae_rows),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows, ``PEPSProofs.ReadoutBorn.cbCurve_measured_site),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows, ``PEPSProofs.ReadoutBorn.cbCurve_full_site),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample, ``PEPSProofs.ReadoutBorn.cbCurve_site_slice_rotation),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample, ``PEPSProofs.ReadoutBorn.cbCurve_site_full_rotation),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample, ``PEPSProofs.ReadoutBorn.cbCurve_slice_endpoint),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample, ``PEPSProofs.ReadoutBorn.cbCurve_full_endpoint),
    (``PEPSProofs.ReadoutBorn.cbCurve_ordinary_resample, ``PEPSProofs.ReadoutBorn.cbCurve_site_average),
    (``PEPSProofs.ReadoutBorn.cbCurve_measured_site, ``PEPSProofs.ReadoutBorn.cbCurve_measured),
    (``PEPSProofs.ReadoutBorn.cbCurve_measured_site, ``PEPSProofs.ReadoutBorn.cbCurve_site_blocks),
    (``PEPSProofs.ReadoutBorn.cbCurve_full_site, ``PEPSProofs.ReadoutBorn.cbCurve_unmeasured),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_average, ``PEPSProofs.ReadoutBorn.cbCurve_test_mean),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_average, ``PEPSProofs.ReadoutBorn.cbCurve_site_score),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_average, ``PEPSProofs.ReadoutBorn.cbCurve_input_size),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_average, ``PEPSProofs.ReadoutBorn.cbCurve_site_reference),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_score, ``PEPSProofs.ReadoutBorn.cbCurve_half_score),
    (``PEPSProofs.ReadoutBorn.cbCurve_site_score, ``PEPSProofs.ReadoutBorn.cbWard_replace_born),
    (``PEPSProofs.ReadoutBorn.cbCurve_half_score, ``PEPSProofs.ReadoutBorn.cbCurve_endpoint_energy),
    (``PEPSProofs.ReadoutBorn.cbCurve_measured, ``PEPSProofs.ReadoutBorn.cbCurve_fine_integral),
    (``PEPSProofs.ReadoutBorn.cbCurve_measured, ``PEPSProofs.ReadoutBorn.cbCurve_block_price),
    (``PEPSProofs.ReadoutBorn.cbCurve_measured, ``PEPSProofs.ReadoutBorn.cbCurve_fine_haar),
    (``PEPSProofs.ReadoutBorn.cbCurve_unmeasured, ``PEPSProofs.ReadoutBorn.cbCurve_fine_integral),
    (``PEPSProofs.ReadoutBorn.cbCurve_unmeasured, ``PEPSProofs.ReadoutBorn.cbCurve_fine),
    (``PEPSProofs.ReadoutBorn.cbCurve_unmeasured, ``PEPSProofs.UniformFrontier.charges_decrease),
    (``PEPSProofs.ReadoutBorn.cbCurve_unmeasured, ``PEPSProofs.ReadoutBorn.cbCurve_full_price),
    (``PEPSProofs.ReadoutBorn.cbCurve_fine_integral, ``PEPSProofs.ReadoutBorn.HigherWard.price_antitone),
    (``PEPSProofs.ReadoutBorn.cbCurve_singleton_rows, ``PEPSProofs.ReadoutBorn.cbWard_three_ordinary),
    (``PEPSProofs.ReadoutBorn.cbCurve_singleton_rows, ``PEPSProofs.ReadoutBorn.cbCurve_curvature),
    (``PEPSProofs.ReadoutBorn.cbCurve_singleton_rows, ``PEPSProofs.ReadoutBorn.cbCurve_slices_of_trace_one),
    (``PEPSProofs.ReadoutBorn.cbCurve_singleton_rows, ``PEPSProofs.ReadoutBorn.HigherWard.measured_singleton),
    (``PEPSProofs.ReadoutBorn.cbCurve_singleton_rows, ``PEPSProofs.ReadoutBorn.CheckerboardStar.singletonCurvature_prices),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_empty_rows, ``PEPSProofs.ReadoutBorn.cbCurve_singleton_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_empty_rows, ``PEPSProofs.ReadoutBorn.cbCurve_ordinary_rows),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_empty_rows, ``PEPSProofs.ReadoutBorn.checkerboard_physical_prices),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_empty_rows, ``PEPSProofs.ReadoutBorn.checkerboard_local_mean_total),
    (``PEPSProofs.ReadoutBorn.checkerboard_signed_empty_rows, ``PEPSProofs.ReadoutBorn.checkerboard_input_mean_no_spectators)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the curvature estimate"
