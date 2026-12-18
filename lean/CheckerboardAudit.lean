import PEPSProofs.CheckerboardJointSampling
import PEPSProofs.DenseBathSamplingTheorem
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.site_tail
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.caps_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.caps_mix
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_weight_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.site_mass
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.component
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.cost_adjusted
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.premium_ge_one
#print axioms PEPSProofs.deletion_weighted_inverse_first_laplace
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.inverse_nat
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.inverse_even
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.diagonal
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.mixed_nat
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.mixed
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.mixed_gamma
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.closed
#print axioms PEPSProofs.ReadoutBorn.RowPair.probe_bound
#print axioms PEPSProofs.ReadoutBorn.RowPair.collision
#print axioms PEPSProofs.ReadoutBorn.RowPair.cost_eq
#print axioms PEPSProofs.ReadoutBorn.RowPair.gaussian_rows
#print axioms PEPSProofs.ReadoutBorn.RowPair.traced_probe
#print axioms PEPSProofs.ReadoutBorn.RowPair.selected_probe
#print axioms PEPSProofs.ReadoutBorn.RowPair.profile_le
#print axioms PEPSProofs.ReadoutBorn.RowPair.fourth_profile
#print axioms PEPSProofs.ReadoutBorn.RowPair.closed_endpoint
#print axioms PEPSProofs.ReadoutBorn.RowPair.endpoint_rows
#print axioms PEPSProofs.ReadoutBorn.RowPair.double_moment
#print axioms PEPSProofs.ReadoutBorn.RowPair.skipped
#print axioms PEPSProofs.ReadoutBorn.RowPair.split_powers
#print axioms PEPSProofs.ReadoutBorn.RowPair.joint
#print axioms PEPSProofs.ReadoutBorn.RowPair.one_le_factor
#print axioms PEPSProofs.ReadoutBorn.RowPair.price_ge_one
#print axioms PEPSProofs.ReadoutBorn.RowPair.price_anti
#print axioms PEPSProofs.ReadoutBorn.RowPair.cost_price
#print axioms PEPSProofs.ReadoutBorn.RowPair.cost_le_cavity
#print axioms PEPSProofs.ReadoutBorn.RowPair.joint_closed
#print axioms PEPSProofs.ReadoutBorn.RowPair.step_ae
#print axioms PEPSProofs.ReadoutBorn.RowPair.cavity_ge_one
#print axioms PEPSProofs.ReadoutBorn.RowPair.cavity_antitone
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.one_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.normalized
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.gauge_discount
#print axioms PEPSProofs.ReadoutBorn.denseBath_gauge_orientation
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.two_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.crossing
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.torus_fields
#print axioms PEPSProofs.ReadoutBorn.denseBath_orientation_by_rule
#print axioms PEPSProofs.ReadoutBorn.denseBath_crossRatioTwoHoleActivity_sq_lintegral_le
#print axioms PEPSProofs.ReadoutBorn.denseBath_bornDefectSupportTerm_fractional_lintegral_le
#print axioms PEPSProofs.ReadoutBorn.DenseBathSpinRule.five_le
#print axioms PEPSProofs.ReadoutBorn.DenseBathSpinRule.one_le_cavity
#print axioms PEPSProofs.ReadoutBorn.DenseBathSpinRule.cavity_anti
#print axioms PEPSProofs.ReadoutBorn.DenseBathSpinRule.step
#print axioms PEPSProofs.ReadoutBorn.denseBath_cavity_lintegral_le
#print axioms PEPSProofs.ReadoutBorn.denseBath_packedInflation_ge_one
#print axioms PEPSProofs.ReadoutBorn.denseBath_support_weight_of_packing
#print axioms PEPSProofs.ReadoutBorn.denseBath_support_weight_combine
#print axioms PEPSProofs.ReadoutBorn.denseBath_fractionalSupportWeight_of_deletion
#print axioms PEPSProofs.ReadoutBorn.denseBath_fractionalSupportWeight
#print axioms PEPSProofs.ReadoutBorn.denseBath_fractional_decay_of_packing
#print axioms PEPSProofs.ReadoutBorn.checkerboardContourRows_ge_two
#print axioms PEPSProofs.ReadoutBorn.checkerboard_densePacking
#print axioms PEPSProofs.ReadoutBorn.checkerboard_denseRate
#print axioms PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath
#print axioms PEPSProofs.ReadoutBorn.checkerboard_joint_of_step
#print axioms PEPSProofs.ReadoutBorn.checkerboard_joint_sampling
#print axioms PEPSProofs.ReadoutBorn.checkerboard_fixed_of_step
#print axioms PEPSProofs.ReadoutBorn.checkerboard_counted_of_step
#print axioms PEPSProofs.ReadoutBorn.denseBath_fixedProfile_log_decay
#print axioms PEPSProofs.ReadoutBorn.denseBath_fixedProfile_theorem
#print axioms PEPSProofs.ReadoutBorn.denseBath_countedSampler
#print axioms PEPSProofs.ReadoutBorn.torus_closedNeighborhood_contacts
#print axioms PEPSProofs.ReadoutBorn.torus_closedNeighborhood_perimeter_insert_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.contacts
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.block
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.last
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.degree_contacts
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_contacts
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.ring
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.peeling
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_order
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_plan
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.weighted_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.costs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.selected_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.multi_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.traced_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.traced_step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.charges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.cavity
#print axioms PEPSProofs.ReadoutBorn.prod_edge_sites_of_degree_four
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.gauge_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.gauge_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.discount_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.discount_eq_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.edge_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.edge_comm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.crossing
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.physical_discount
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.activity
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.edge_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.row_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.normalized
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.prices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.physical_site
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.weighted_prices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.weights_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.inflation_ge_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.packing
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.support
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.gain_sq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.gain_lt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.area_power
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.perimeter_power
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.contour_lt
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.rate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.fractional_decay
#print axioms PEPSProofs.ReadoutBorn.denseBath_combine_of_power
#print axioms PEPSProofs.ReadoutBorn.denseBath_fractional_decay_of_support
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.rows_ge_two
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.checked
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.shape
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.spin_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.activity
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.three
#print axioms PEPSProofs.ReadoutBorn.MixedProbe.three_of_shape
#print axioms PEPSProofs.ReadoutBorn.checkerboard_leafCount
#print axioms PEPSProofs.ReadoutBorn.checkerboard_polygon_tight
#print axioms PEPSProofs.ReadoutBorn.checkerboard_polygon_series
#print axioms PEPSProofs.ReadoutBorn.torus_side_corner
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.mono
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.add
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.block
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.cheap
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.corner
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Charges.leg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.Contacts.enlarge
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.leaves_insert
#print axioms PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_corners
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.margin_ge_one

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

open PEPSProofs.ReadoutBorn

example : CheckerboardContourRange 15 2 := Or.inl (by decide)
example : ¬ CheckerboardContourRange 5 92 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 6 70 := Or.inr ⟨by decide, by decide⟩
example : ¬ CheckerboardContourRange 6 69 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 7 23 := Or.inr ⟨by decide, by decide⟩
example : ¬ CheckerboardContourRange 7 22 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 8 12 := Or.inr ⟨by decide, by decide⟩
example : ¬ CheckerboardContourRange 8 11 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 9 7 := Or.inr ⟨by decide, by decide⟩
example : ¬ CheckerboardContourRange 9 6 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 10 5 := Or.inr ⟨by decide, by decide⟩
example : ¬ CheckerboardContourRange 10 4 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 11 4 := Or.inr ⟨by decide, by decide⟩
example : ¬ CheckerboardContourRange 11 3 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 12 3 := Or.inr ⟨by decide, by decide⟩
example : ¬ CheckerboardContourRange 12 2 := by unfold CheckerboardContourRange; decide
example : CheckerboardContourRange 13 2 := Or.inr ⟨by decide, by decide⟩
example : CheckerboardContourRange 13 2 := Or.inl (by decide)
example : CheckerboardContourRange 14 2 := Or.inr ⟨by decide, by decide⟩
example : CheckerboardContourRange 14 2 := Or.inl (by decide)

run_cmd do
  let edges : List (Name × Name) := [
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.edge_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.normalized),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.prices),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.physical_site, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.row_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.physical_discount, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.physical_site),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.physical_discount),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_le, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.crossing),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.weighted_prices),
    (``PEPSProofs.ReadoutBorn.RowPair.step_ae, ``PEPSProofs.ReadoutBorn.bornTiltDeletionStep_closed_ae),
    (``PEPSProofs.ReadoutBorn.RowPair.step_ae, ``PEPSProofs.ReadoutBorn.RowPair.joint_closed),
    (``PEPSProofs.ReadoutBorn.RowPair.joint_closed, ``PEPSProofs.ReadoutBorn.RowPair.joint),
    (``PEPSProofs.ReadoutBorn.RowPair.joint_closed, ``PEPSProofs.ReadoutBorn.RowPair.closed_endpoint),
    (``PEPSProofs.ReadoutBorn.RowPair.joint_closed, ``PEPSProofs.ReadoutBorn.RowPair.skipped),
    (``PEPSProofs.ReadoutBorn.RowPair.joint_closed, ``PEPSProofs.ReadoutBorn.RowPair.cost_le_cavity),
    (``PEPSProofs.ReadoutBorn.RowPair.closed_endpoint, ``PEPSProofs.ReadoutBorn.RowPair.profile_le),
    (``PEPSProofs.ReadoutBorn.RowPair.closed_endpoint, ``PEPSProofs.ReadoutBorn.RowPair.fourth_profile),
    (``PEPSProofs.ReadoutBorn.RowPair.fourth_profile, ``PEPSProofs.ReadoutBorn.RowPair.gaussian_rows),
    (``PEPSProofs.ReadoutBorn.RowPair.gaussian_rows, ``PEPSProofs.ReadoutBorn.RowPair.collision),
    (``PEPSProofs.ReadoutBorn.RowPair.gaussian_rows, ``PEPSProofs.ReadoutBorn.RowPair.endpoint_rows),
    (``PEPSProofs.ReadoutBorn.RowPair.gaussian_rows, ``PEPSProofs.ReadoutBorn.RowPair.probe_bound),
    (``PEPSProofs.ReadoutBorn.RowPair.probe_bound, ``PEPSProofs.ReadoutBorn.MixedProbe.mixed_nat),
    (``PEPSProofs.ReadoutBorn.MixedProbe.mixed_nat, ``PEPSProofs.ReadoutBorn.MixedProbe.diagonal),
    (``PEPSProofs.ReadoutBorn.MixedProbe.diagonal, ``PEPSProofs.ReadoutBorn.MixedProbe.inverse_nat),
    (``PEPSProofs.ReadoutBorn.RowPair.joint, ``PEPSProofs.ReadoutBorn.MixedProbe.interpolate),
    (``PEPSProofs.ReadoutBorn.RowPair.endpoint_rows, ``PEPSProofs.ReadoutBorn.RowPair.three_rows),
    (``PEPSProofs.ReadoutBorn.RowPair.endpoint_rows, ``PEPSProofs.ReadoutBorn.RowPair.two_rows),
    (``PEPSProofs.ReadoutBorn.MixedProbe.inverse_nat, ``PEPSProofs.deletion_weighted_inverse_first_laplace),
    (``PEPSProofs.ReadoutBorn.denseBath_cavity_lintegral_le, ``PEPSProofs.ReadoutBorn.DenseBathSpinRule.step),
    (``PEPSProofs.ReadoutBorn.DenseBathSpinRule.step, ``PEPSProofs.ReadoutBorn.RowPair.step_ae),
    (``PEPSProofs.ReadoutBorn.DenseBathSpinRule.step, ``PEPSProofs.ReadoutBorn.denseBath_cavityStep_ae),
    (``PEPSProofs.ReadoutBorn.checkerboard_joint_sampling, ``PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath),
    (``PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath, ``PEPSProofs.ReadoutBorn.checkerboard_denseRate),
    (``PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath, ``PEPSProofs.ReadoutBorn.denseBath_fractional_decay_of_packing),
    (``PEPSProofs.ReadoutBorn.denseBath_fractional_decay_of_packing, ``PEPSProofs.ReadoutBorn.denseBath_fractionalSupportWeight),
    (``PEPSProofs.ReadoutBorn.denseBath_fractionalSupportWeight, ``PEPSProofs.ReadoutBorn.denseBath_fractionalSupportWeight_of_deletion),
    (``PEPSProofs.ReadoutBorn.denseBath_fractionalSupportWeight_of_deletion, ``PEPSProofs.ReadoutBorn.denseBath_bornDefectSupportTerm_fractional_lintegral_le),
    (``PEPSProofs.ReadoutBorn.denseBath_bornDefectSupportTerm_fractional_lintegral_le, ``PEPSProofs.ReadoutBorn.denseBath_crossRatioTwoHoleActivity_sq_lintegral_le),
    (``PEPSProofs.ReadoutBorn.denseBath_crossRatioTwoHoleActivity_sq_lintegral_le, ``PEPSProofs.ReadoutBorn.denseBath_orientation_by_rule),
    (``PEPSProofs.ReadoutBorn.denseBath_orientation_by_rule, ``PEPSProofs.ReadoutBorn.denseBath_gauge_orientation),
    (``PEPSProofs.ReadoutBorn.denseBath_gauge_orientation, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.torus_fields),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le, ``PEPSProofs.ReadoutBorn.wickGraphSpinWeight_le_gauged_of_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le, ``PEPSProofs.ReadoutBorn.sum_wickSupportFields_fixed_root),
    (``PEPSProofs.ReadoutBorn.denseBath_fractionalSupportWeight, ``PEPSProofs.ReadoutBorn.denseBath_cavity_lintegral_le),
    (``PEPSProofs.ReadoutBorn.checkerboard_denseRate, ``PEPSProofs.ReadoutBorn.checkerboard_polygon_series),
    (``PEPSProofs.ReadoutBorn.checkerboard_joint_sampling, ``PEPSProofs.ReadoutBorn.checkerboard_joint_of_step),
    (``PEPSProofs.ReadoutBorn.checkerboard_joint_of_step, ``PEPSProofs.ReadoutBorn.checkerboard_fixed_of_step),
    (``PEPSProofs.ReadoutBorn.checkerboard_joint_of_step, ``PEPSProofs.ReadoutBorn.checkerboard_counted_of_step),
    (``PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath, ``PEPSProofs.ReadoutBorn.checkerboard_densePacking),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.step),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.cavity, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.charges),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.step, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.traced_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.traced_step, ``PEPSProofs.ReadoutBorn.MixedProbe.three_of_shape),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.traced_step, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.traced_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.step, ``PEPSProofs.ReadoutBorn.RowPair.step_ae),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.step, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.selected_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.step, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.multi_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.step, ``PEPSProofs.ReadoutBorn.denseBath_rootStep_ae),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.step, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.premium_ge_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.packing, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.premium_ge_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.premium_ge_one, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.caps_mix),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.caps_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.contour_lt, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.caps_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps, ``PEPSProofs.ReadoutBorn.weighted_rootedTorusSupportTail_of_summable),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_weight_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_tail, ``PEPSProofs.ReadoutBorn.contourSupportTail),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_tail, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_mass),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_mass, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.component),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_mass, ``PEPSProofs.ReadoutBorn.neighborhoodRing_card_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_mass, ``PEPSProofs.ReadoutBorn.rootComponents_percolation_sum_le_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.component, ``PEPSProofs.ReadoutBorn.mem_replicaRootComponent),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.weighted_bound, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.cost_adjusted),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.weighted_bound, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_plan),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.weighted_bound, ``PEPSProofs.ReadoutBorn.bornTiltDeletionPlan_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_plan, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_plan, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.peeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_order, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_order, ``PEPSProofs.ReadoutBorn.torus_rootedDeletionPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_contacts, ``PEPSProofs.ReadoutBorn.torus_closedNeighborhood_contacts),
    (``PEPSProofs.ReadoutBorn.torus_closedNeighborhood_perimeter_insert_le, ``PEPSProofs.ReadoutBorn.torus_closedNeighborhood_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.peeling, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.root),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.peeling, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.ring),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.ring, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.block),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.ring, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.last),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.block, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.contacts, ``PEPSProofs.ReadoutBorn.deletionPredecessorLegs_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.contacts, ``PEPSProofs.ReadoutBorn.deletionPredecessorLegs_card),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.activity, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.activity, ``PEPSProofs.ReadoutBorn.crossRatioTwoHoleActivity_sq_lintegral_le_spin),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation, ``PEPSProofs.ReadoutBorn.torus_rootedDeletionPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation, ``PEPSProofs.ReadoutBorn.twice_wickLostInteriorEdges_add_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation, ``PEPSProofs.ReadoutBorn.bornTwoHoleOrientationMoment_le_fields),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation, ``PEPSProofs.ReadoutBorn.sum_wickSupportFields_fixed_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.normalized),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.one_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.two_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor_bound),
    (``PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate),
    (``PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.fractional_decay),
    (``PEPSProofs.ReadoutBorn.checkerboardDecay_of_denseBath, ``PEPSProofs.ReadoutBorn.denseBath_profile_log_decay),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.contour_lt),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.gain_lt),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate, ``PEPSProofs.ReadoutBorn.checkerboard_polygon_tight),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.contour_lt, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.area_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.contour_lt, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.perimeter_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.fractional_decay, ``PEPSProofs.ReadoutBorn.denseBath_fractional_decay_of_support),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.support, ``PEPSProofs.ReadoutBorn.checkerboard_leafCount),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.fractional_decay, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.support),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.support, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.cavity),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.support, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.support, ``PEPSProofs.ReadoutBorn.denseBath_combine_of_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.support, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.packing),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.support, ``PEPSProofs.ReadoutBorn.bornDefectSupportTerm_fractional_lintegral_le_of_activity),
    (``PEPSProofs.ReadoutBorn.denseBath_fractional_decay_of_support, ``PEPSProofs.ReadoutBorn.denseBath_crossRatioSupport_weight_sum),
    (``PEPSProofs.ReadoutBorn.denseBath_fractional_decay_of_support, ``PEPSProofs.ReadoutBorn.bornDefectCrossRatio_fractional_le_supportSum),
    (``PEPSProofs.ReadoutBorn.MixedProbe.three, ``PEPSProofs.ReadoutBorn.MixedProbe.three_of_shape),
    (``PEPSProofs.ReadoutBorn.MixedProbe.three_of_shape, ``PEPSProofs.ReadoutBorn.MixedProbe.closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.activity),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity, ``PEPSProofs.ReadoutBorn.denseBath_gauge_orientation),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.gauge_discount),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.spin_pos, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.gauge_discount),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.contour_lt, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.traced_step, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.multi_price, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.selected_price, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.shape, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.rows_ge_two),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.gain_lt, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.checked),
    (``PEPSProofs.ReadoutBorn.checkerboard_densePacking, ``PEPSProofs.ReadoutBorn.checkerboard_leafCount),
    (``PEPSProofs.ReadoutBorn.checkerboard_polygon_series, ``PEPSProofs.ReadoutBorn.checkerboard_polygon_tight),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.peeling, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Contacts.enlarge),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.peeling, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.leaves_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_plan, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_corners),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.torus_corners, ``PEPSProofs.ReadoutBorn.torus_side_corner),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.last, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.corner),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.last, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.add),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.last, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.cheap),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.corner, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.cheap),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.corner, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.add),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.block, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.block),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.block, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Charges.leg),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.cheap, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Charges.leg),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.cheap, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.add),
    (``PEPSProofs.ReadoutBorn.CheckerboardPlan.Paid.add, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.rate, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.packing, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.margin_ge_one)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the checkerboard sampling bounds"
