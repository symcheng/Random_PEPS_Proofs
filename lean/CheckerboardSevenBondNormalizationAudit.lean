import PEPSProofs.CheckerboardSevenBondNormalization
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.match_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.all_pairs
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full_value
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.left_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.right_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty_value
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_labels
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_sector
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinMatch),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_sum, ``PEPSProofs.ReadoutBorn.wickBondWeightSum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_sum, ``Equiv.arrowProdEquivProdArrow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_pairs, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_pairs, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_pairs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin_sum, ``PEPSProofs.ReadoutBorn.wickBondWeightSum_eq_normalized_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_full_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.edgeSpin_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondObservable_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.bondKernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.match_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_zero, ``PEPSProofs.ReadoutBorn.wickBondWeightSum_eq_normalized_weight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.right_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.right_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.left_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty_value, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.right_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_labels, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_labels, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_labels, ``PEPSProofs.ReadoutBorn.wickDelta),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_sector, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_labels),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_sector, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_bijective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_sector, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packed_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_sector, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.flags_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_sector, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary_sector),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernel_boundary, ``norm_pow)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Boundary trace, empty and full free sets, and normalization by relative permutation length."
