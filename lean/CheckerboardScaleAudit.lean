import PEPSProofs.CheckerboardScaledEndpoint
import PEPSProofs.CheckerboardScaledChild
import PEPSProofs.CheckerboardScaledPrices
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.factor_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.leg_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.table
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.endpoint_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.even_table
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.seven_even
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.parity_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.credit_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.product_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.weight_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scale_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.white_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.family_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.spectator_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.start_rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.starting_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.detached_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.profile_zero
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scale_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.parent
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.child_degree
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.child
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.parity_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_parity
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.credit_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_parity
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.coefficient
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.ratio_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.ratio_cancel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.color
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.detached_child
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.input_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.input_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_input
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_input
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.slack
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.row_comparison
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.signed_comparison
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.finite_prices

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
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.endpoint_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardScale.factor_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.endpoint_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardScale.table),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.seven_even, ``PEPSProofs.ReadoutBorn.CheckerboardScale.even_table),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.credit_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parity_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scale_pos, ``PEPSProofs.ReadoutBorn.CheckerboardScale.weight_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.white_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parity_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.family_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.endpoint_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.family_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.seven_even),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.family_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.product_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.spectator_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.family_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.starting_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.family_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.starting_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.start_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.starting_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.credit_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.detached_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.start_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.detached_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.endpoint_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scale_eq, ``PEPSProofs.ReadoutBorn.CheckerboardScale.profile_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.child_degree, ``PEPSProofs.ReadoutBorn.CheckerboardScale.profile_zero),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scale_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.child_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_parity, ``PEPSProofs.ReadoutBorn.CheckerboardScale.credit_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_parity, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parity_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.coefficient, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parity_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.coefficient, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parity_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.ratio_pos, ``PEPSProofs.ReadoutBorn.CheckerboardScale.leg_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.ratio_cancel, ``PEPSProofs.ReadoutBorn.CheckerboardScale.leg_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.child),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parent),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.color),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.coefficient),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_parity),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.ratio_cancel),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.child),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parent),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.color),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.coefficient),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_parity),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.ratio_cancel),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.detached_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.child),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.detached_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parent),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.detached_child, ``PEPSProofs.ReadoutBorn.CheckerboardScale.parity_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.input_le, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scale_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_input, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_child),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_input, ``PEPSProofs.ReadoutBorn.CheckerboardScale.input_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_input, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_child),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_input, ``PEPSProofs.ReadoutBorn.CheckerboardScale.input_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_input, ``PEPSProofs.ReadoutBorn.CheckerboardScale.input_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_input, ``PEPSProofs.ReadoutBorn.CheckerboardScale.spectator_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.row_comparison, ``PEPSProofs.ReadoutBorn.CheckerboardScale.slack)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for scaled endpoints, deletion inputs and prices"
