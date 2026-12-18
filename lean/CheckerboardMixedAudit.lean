import PEPSProofs.CheckerboardMixedMatrix
import PEPSProofs.CheckerboardWardTorus
import Lean

#print axioms PEPSProofs.ReadoutBorn.cbMixed_kernel
#print axioms PEPSProofs.ReadoutBorn.cbMixed_cauchy
#print axioms PEPSProofs.ReadoutBorn.cbMixed_sqrt_price
#print axioms PEPSProofs.ReadoutBorn.cbMixed_endpoint_price
#print axioms PEPSProofs.ReadoutBorn.cbMixed_local_price
#print axioms PEPSProofs.ReadoutBorn.cbMixed_haar_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_nonneg
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_mean
#print axioms PEPSProofs.ReadoutBorn.cbMixed_scalar_mean
#print axioms PEPSProofs.ReadoutBorn.cbMixed_boundary
#print axioms PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint
#print axioms PEPSProofs.ReadoutBorn.cbMixed_scalar_of_probes
#print axioms PEPSProofs.ReadoutBorn.cbMixed_inverse_le
#print axioms PEPSProofs.ReadoutBorn.cbMixed_moment_le
#print axioms PEPSProofs.ReadoutBorn.cbMixed_price_eq
#print axioms PEPSProofs.ReadoutBorn.cbMixed_real_sq
#print axioms PEPSProofs.ReadoutBorn.cbMixed_real_bound
#print axioms PEPSProofs.ReadoutBorn.cbMixed_scalar_same
#print axioms PEPSProofs.ReadoutBorn.cbMixed_sign_trace
#print axioms PEPSProofs.ReadoutBorn.cbMixed_sign_size
#print axioms PEPSProofs.ReadoutBorn.cbMixed_block_entry
#print axioms PEPSProofs.ReadoutBorn.cbMixed_sign_difference
#print axioms PEPSProofs.ReadoutBorn.cbMixed_difference_bound
#print axioms PEPSProofs.ReadoutBorn.cbMixed_block_swap
#print axioms PEPSProofs.ReadoutBorn.cbMixed_variance
#print axioms PEPSProofs.ReadoutBorn.cbMixed_variance_mean
#print axioms PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks
#print axioms PEPSProofs.ReadoutBorn.cbMixed_pad_apply
#print axioms PEPSProofs.ReadoutBorn.cbMixed_pad_trace
#print axioms PEPSProofs.ReadoutBorn.cbMixed_pad_norm
#print axioms PEPSProofs.ReadoutBorn.cbMixed_pad_pair
#print axioms PEPSProofs.ReadoutBorn.cbMixed_row_same
#print axioms PEPSProofs.ReadoutBorn.cbMixed_row_blocks
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_factor
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_factor_le
#print axioms PEPSProofs.ReadoutBorn.cbMixed_sum_price
#print axioms PEPSProofs.ReadoutBorn.cbMixed_trace_slice
#print axioms PEPSProofs.ReadoutBorn.cbMixed_trace_full
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_identity
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_site
#print axioms PEPSProofs.ReadoutBorn.cbMixed_full_denominator
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_retained
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_unmeasured_ref
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_weaken
#print axioms PEPSProofs.ReadoutBorn.cbMixed_score_ae
#print axioms PEPSProofs.ReadoutBorn.cbMixed_integrate_root
#print axioms PEPSProofs.ReadoutBorn.cbMixed_probe_of_site
#print axioms PEPSProofs.ReadoutBorn.cbMixed_scalar_rows
#print axioms PEPSProofs.ReadoutBorn.cbMixed_scalar
#print axioms PEPSProofs.ReadoutBorn.cbMixed_full_coordinate
#print axioms PEPSProofs.ReadoutBorn.cbMixed_full_sum
#print axioms PEPSProofs.ReadoutBorn.cbMixed_div_sum
#print axioms PEPSProofs.ReadoutBorn.cbMixed_row_preserve
#print axioms PEPSProofs.ReadoutBorn.cbMixed_row_reference
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_site
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_sites
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_ae
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix_rows
#print axioms PEPSProofs.ReadoutBorn.cbMixed_matrix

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
    (``PEPSProofs.ReadoutBorn.cbMixed_cauchy, ``PEPSProofs.ReadoutBorn.cbMixed_kernel),
    (``PEPSProofs.ReadoutBorn.cbMixed_endpoint_price, ``PEPSProofs.ReadoutBorn.cbWard_square_eq),
    (``PEPSProofs.ReadoutBorn.cbMixed_endpoint_price, ``PEPSProofs.ReadoutBorn.cbWard_trace_positive_rows),
    (``PEPSProofs.ReadoutBorn.cbMixed_endpoint_price, ``PEPSProofs.ReadoutBorn.cbMixed_cauchy),
    (``PEPSProofs.ReadoutBorn.cbMixed_endpoint_price, ``PEPSProofs.ReadoutBorn.cbWard_score_integrable_rows),
    (``PEPSProofs.ReadoutBorn.cbMixed_endpoint_price, ``PEPSProofs.ReadoutBorn.cbWard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbMixed_endpoint_price, ``PEPSProofs.ReadoutBorn.cbMixed_sqrt_price),
    (``PEPSProofs.ReadoutBorn.cbMixed_local_price, ``PEPSProofs.ReadoutBorn.cbMixed_endpoint_price),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_nonneg, ``PEPSProofs.ReadoutBorn.cbMixed_haar_nonneg),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_mean, ``PEPSProofs.ReadoutBorn.cbMixed_local_price),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_mean, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_nonneg),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_mean, ``PEPSProofs.ReadoutBorn.cbMixed_haar_nonneg),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_mean, ``PEPSProofs.ReadoutBorn.cbMixed_local_price),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint, ``PEPSProofs.ReadoutBorn.cbStart_price_le),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint, ``PEPSProofs.ReadoutBorn.cbMixed_boundary),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint, ``PEPSProofs.ReadoutBorn.cbMixed_haar_nonneg),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint, ``PEPSProofs.ReadoutBorn.cbWard_scalar_haar),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint, ``PEPSProofs.ReadoutBorn.cbWard_scalar_factor),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint, ``PEPSProofs.ReadoutBorn.cbWard_scalar_score),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_of_probes, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_of_probes, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_endpoint),
    (``PEPSProofs.ReadoutBorn.cbMixed_inverse_le, ``PEPSProofs.LargeBondFrontier.inverseSecond_le),
    (``PEPSProofs.ReadoutBorn.cbMixed_moment_le, ``PEPSProofs.ReadoutBorn.cbMixed_inverse_le),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_same, ``PEPSProofs.deletion_scalar_density_bound),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_same, ``PEPSProofs.ReadoutBorn.cbMixed_price_eq),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_same, ``PEPSProofs.ReadoutBorn.cbMixed_real_bound),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_same, ``PEPSProofs.ReadoutBorn.cbMixed_real_sq),
    (``PEPSProofs.ReadoutBorn.cbMixed_sign_difference, ``PEPSProofs.ReadoutBorn.cbMixed_block_entry),
    (``PEPSProofs.ReadoutBorn.cbMixed_sign_difference, ``PEPSProofs.ReadoutBorn.cbCurve_probe),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.deletion_row_density_integral),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.ReadoutBorn.cbMixed_sign_trace),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.ReadoutBorn.cbMixed_sign_size),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.ReadoutBorn.cbMixed_real_bound),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.ReadoutBorn.cbMixed_sign_difference),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.ReadoutBorn.cbMixed_real_sq),
    (``PEPSProofs.ReadoutBorn.cbMixed_difference_bound, ``PEPSProofs.ReadoutBorn.cbMixed_price_eq),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_same),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_variance_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_difference_bound),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_block_swap),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_variance),
    (``PEPSProofs.ReadoutBorn.cbMixed_pad_trace, ``PEPSProofs.ReadoutBorn.cbMixed_pad_apply),
    (``PEPSProofs.ReadoutBorn.cbMixed_pad_norm, ``PEPSProofs.ReadoutBorn.cbMixed_pad_apply),
    (``PEPSProofs.ReadoutBorn.cbMixed_pad_pair, ``PEPSProofs.ReadoutBorn.cbMixed_pad_apply),
    (``PEPSProofs.ReadoutBorn.cbMixed_pad_pair, ``PEPSProofs.ReadoutBorn.cbMixed_block_entry),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_same, ``PEPSProofs.deletion_row_density_integral),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_blocks, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_row_same),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_pad_trace),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_pad_pair),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_blocks, ``PEPSProofs.ReadoutBorn.cbMixed_pad_norm),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_factor, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_factor_le, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_factor),
    (``PEPSProofs.ReadoutBorn.cbMixed_sum_price, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_factor_le),
    (``PEPSProofs.ReadoutBorn.cbMixed_sum_price, ``PEPSProofs.ReadoutBorn.cbMixed_inverse_le),
    (``PEPSProofs.ReadoutBorn.cbMixed_sum_price, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_nonneg),
    (``PEPSProofs.ReadoutBorn.cbMixed_trace_slice, ``PEPSProofs.ReadoutBorn.cbWard_replace_defect),
    (``PEPSProofs.ReadoutBorn.cbMixed_trace_slice, ``PEPSProofs.ReadoutBorn.cbWard_replace_root),
    (``PEPSProofs.ReadoutBorn.cbMixed_trace_full, ``PEPSProofs.ReadoutBorn.cbWard_replace_defect),
    (``PEPSProofs.ReadoutBorn.cbMixed_trace_full, ``PEPSProofs.ReadoutBorn.cbWard_replace_root),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_site, ``PEPSProofs.ReadoutBorn.cbWard_replace_born),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_site, ``PEPSProofs.ReadoutBorn.cbMixed_score_identity),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_site, ``PEPSProofs.ReadoutBorn.cbCurve_input_size),
    (``PEPSProofs.ReadoutBorn.cbMixed_full_denominator, ``PEPSProofs.ReadoutBorn.cbCurve_site_reference),
    (``PEPSProofs.ReadoutBorn.cbMixed_full_denominator, ``PEPSProofs.ReadoutBorn.cbCurve_probe),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_retained, ``PEPSProofs.ReadoutBorn.cbMixed_score_site),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_retained, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_retained, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_same),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_score_site),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_trace_slice),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_full_denominator),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref, ``PEPSProofs.ReadoutBorn.cbCurve_site_blocks),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref, ``PEPSProofs.ReadoutBorn.cbCurve_probe),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_unmeasured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_score_site),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_unmeasured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_trace_full),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_unmeasured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_full_denominator),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_unmeasured_ref, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_unmeasured_ref, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_same),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_weaken, ``PEPSProofs.ReadoutBorn.cbWard_input_nonneg),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_weaken, ``PEPSProofs.ReadoutBorn.cbMixed_moment_le),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbWard_inputs_ae_rows),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbMixed_score_retained),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbMixed_trace_slice),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbMixed_score_weaken),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbMixed_score_measured_ref),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbMixed_trace_full),
    (``PEPSProofs.ReadoutBorn.cbMixed_score_ae, ``PEPSProofs.ReadoutBorn.cbMixed_score_unmeasured_ref),
    (``PEPSProofs.ReadoutBorn.cbMixed_integrate_root, ``PEPSProofs.ReadoutBorn.cbWard_replace_preserving),
    (``PEPSProofs.ReadoutBorn.cbMixed_integrate_root, ``PEPSProofs.ReadoutBorn.checkerboard_input_weighted),
    (``PEPSProofs.ReadoutBorn.cbMixed_probe_of_site, ``PEPSProofs.ReadoutBorn.cbMixed_integrate_root),
    (``PEPSProofs.ReadoutBorn.cbMixed_probe_of_site, ``PEPSProofs.ReadoutBorn.cbWard_scalar_score),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_rows, ``PEPSProofs.ReadoutBorn.cbMixed_score_ae),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_rows, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_of_probes),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar_rows, ``PEPSProofs.ReadoutBorn.cbMixed_probe_of_site),
    (``PEPSProofs.ReadoutBorn.cbMixed_scalar, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_rows),
    (``PEPSProofs.ReadoutBorn.cbMixed_full_sum, ``PEPSProofs.ReadoutBorn.cbMixed_full_coordinate),
    (``PEPSProofs.ReadoutBorn.cbMixed_full_sum, ``PEPSProofs.ReadoutBorn.cbWard_replace_root),
    (``PEPSProofs.ReadoutBorn.cbMixed_full_sum, ``PEPSProofs.ReadoutBorn.cbWard_delta_replace),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_preserve, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_preserve, ``PEPSProofs.ReadoutBorn.cbMixed_row_same),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_reference, ``PEPSProofs.ReadoutBorn.cbCurve_site_blocks),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_reference, ``PEPSProofs.ReadoutBorn.cbCurve_probe),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_reference, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_row_reference, ``PEPSProofs.ReadoutBorn.cbMixed_row_blocks),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_site, ``PEPSProofs.ReadoutBorn.cbMixed_sum_price),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_site, ``PEPSProofs.ReadoutBorn.cbWard_replace_born),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_site, ``PEPSProofs.ReadoutBorn.cbMixed_div_sum),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbMixed_full_denominator),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbCurve_row_size),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbMixed_trace_slice),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbWard_matrix_sum),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_site),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbMixed_row_preserve),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbMixed_row_reference),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbMixed_trace_full),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites, ``PEPSProofs.ReadoutBorn.cbMixed_full_sum),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_ae, ``PEPSProofs.ReadoutBorn.cbWard_replace_preserving),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_ae, ``PEPSProofs.ReadoutBorn.cbWard_mixed_score_eq_rows),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_ae, ``PEPSProofs.ReadoutBorn.cbWard_inputs_ae_rows),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_ae, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_sites),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_rows, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_ae),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_rows, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_mean),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_rows, ``PEPSProofs.ReadoutBorn.cbMixed_integrate_root),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix_rows, ``PEPSProofs.ReadoutBorn.cbWard_matrix_score),
    (``PEPSProofs.ReadoutBorn.cbMixed_matrix, ``PEPSProofs.ReadoutBorn.cbMixed_matrix_rows)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for mixed squares"
