import PEPSProofs.CheckerboardScaledProbe
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.sqrt_memLp
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.pair_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.probe_nonneg
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.probe_mean
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.probe_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.full_probe
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.block_probe
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.coupled_root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.reference_probe
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.row_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.rows_at_lower
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.root_density
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.unmeasured_rows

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
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.pair_mean, ``PEPSProofs.ReadoutBorn.CheckerboardScale.sqrt_memLp),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_mean, ``PEPSProofs.FrontierHaar.bathLift_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_mean, ``PEPSProofs.FrontierTracelessBasis.numberedObservable_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_mean, ``PEPSProofs.FrontierHaar.bathLift_frobenius_sq),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_mean, ``PEPSProofs.FrontierTracelessBasis.numberedObservable_frobenius_sq),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_mean, ``PEPSProofs.FrontierTracelessBasis.card_product_directions),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_pair, ``PEPSProofs.ReadoutBorn.CheckerboardScale.pair_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_pair, ``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_pair, ``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_pair, ``PEPSProofs.ReadoutBorn.CheckerboardScale.probe_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.full_probe, ``PEPSProofs.ReadoutBorn.cbMixed_row_preserve),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.full_probe, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.full_probe, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_same),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.block_probe, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.block_probe, ``PEPSProofs.ReadoutBorn.cbMixed_row_blocks),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.block_probe, ``PEPSProofs.ReadoutBorn.cbMixed_scalar_blocks),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_pair, ``PEPSProofs.ReadoutBorn.CheckerboardScale.pair_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.coupled_root, ``PEPSProofs.ReadoutBorn.checkerboardGraphRootRay_slice),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.coupled_root, ``PEPSProofs.ReadoutBorn.closedTracedProbe_eq_closedWeightedProbe),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.reference_probe, ``PEPSProofs.ReadoutBorn.CheckerboardScale.coupled_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.reference_probe, ``PEPSProofs.ReadoutBorn.CheckerboardScale.block_probe),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.row_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardScale.matrix_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.row_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.row_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardScale.factor_nonneg),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.row_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardScale.scalar_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.rows_at_lower, ``PEPSProofs.ReadoutBorn.CheckerboardScale.row_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_density, ``PEPSProofs.ReadoutBorn.checkerboardRootInputCoefficient_posSemidef),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.root_density, ``PEPSProofs.ReadoutBorn.checkerboardRootInputCoefficient_trace),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.rows_at_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.root_density),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.row_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.full_probe),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows, ``PEPSProofs.ReadoutBorn.checkerboardSliceSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.measured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.reference_probe),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.unmeasured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.rows_at_lower),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.unmeasured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.root_density),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.unmeasured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.row_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.unmeasured_rows, ``PEPSProofs.ReadoutBorn.CheckerboardScale.full_probe),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.unmeasured_rows, ``PEPSProofs.ReadoutBorn.checkerboardFullSample_measurePreserving)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for paired root probes"
