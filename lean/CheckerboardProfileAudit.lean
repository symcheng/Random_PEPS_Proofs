import PEPSProofs.CheckerboardProfileActivity
import PEPSProofs.CheckerboardInterpolation
import Lean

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
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.checked
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.caps_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.caps_mix
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_weight_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.spin_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardProfile.activity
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
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.site_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail_of_caps, ``PEPSProofs.ReadoutBorn.weighted_rootedTorusSupportTail_of_summable),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_tail, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.mixed_weight_le),
    (``PEPSProofs.ReadoutBorn.denseBath_gauge_orientation, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.torus_fields),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le, ``PEPSProofs.ReadoutBorn.wickGraphSpinWeight_le_gauged_of_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.fields_le, ``PEPSProofs.ReadoutBorn.sum_wickSupportFields_fixed_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.total_bound_offset),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.normalized),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.one_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.two_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor, ``PEPSProofs.ReadoutBorn.CheckerboardGauge.predecessor_bound),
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
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.activity),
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
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity, ``PEPSProofs.ReadoutBorn.denseBath_gauge_orientation),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.activity, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.gauge_discount),
    (``PEPSProofs.ReadoutBorn.CheckerboardProfile.spin_pos, ``PEPSProofs.ReadoutBorn.CheckerboardProfile.gauge_discount)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for row bounds and interpolation"
