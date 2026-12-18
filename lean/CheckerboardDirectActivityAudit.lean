import PEPSProofs.CheckerboardDirectActivity
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.orientation
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.activity

#print axioms PEPSProofs.ReadoutBorn.wickRootOrientationMoment_re_le_product
#print axioms PEPSProofs.ReadoutBorn.wickRootOrientationMoment_re_le_fieldSum
#print axioms PEPSProofs.ReadoutBorn.lintegral_deletionSharpActivity_sq_le_fieldSum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.normalized
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.row_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_fields
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation
#print axioms PEPSProofs.ReadoutBorn.CheckerboardWeighted.activity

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.orientation, ``PEPSProofs.ReadoutBorn.wickRootOrientationMoment_re_le_product),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.orientation, ``PEPSProofs.ReadoutBorn.wickPhysicalFactor_traced),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.orientation, ``PEPSProofs.ReadoutBorn.wickSpinLength_ofSubtype),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.activity, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.orientation),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.activity, ``PEPSProofs.ReadoutBorn.lintegral_deletionSharpActivity_sq_eq_wick),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.activity, ``PEPSProofs.ReadoutBorn.wickRootOrientationMoment_re_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.activity, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_fields),
    (``PEPSProofs.ReadoutBorn.lintegral_deletionSharpActivity_sq_le_fieldSum, ``PEPSProofs.ReadoutBorn.wickRootOrientationMoment_re_le_fieldSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.normalized, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.normalized),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_sum, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.total_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_sum, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.orientation),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.activity, ``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_orientation),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_fields, ``PEPSProofs.ReadoutBorn.torus_rootedDeletionPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.torus_fields, ``PEPSProofs.ReadoutBorn.twice_wickLostInteriorEdges_add_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardWeighted.field_sum, ``PEPSProofs.ReadoutBorn.sum_wickSupportFields_fixed_root)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for one marked root and the weighted spin rows"
