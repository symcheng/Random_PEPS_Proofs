import PEPSProofs.CheckerboardScaledCurve
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.curve_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.curve_fine_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.curve_measured
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.curve_full
#print axioms PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square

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
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_fine_bound, ``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_fine_bound, ``PEPSProofs.ReadoutBorn.cbCurve_fine),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_measured, ``PEPSProofs.ReadoutBorn.cbCurve_block_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_measured, ``PEPSProofs.ReadoutBorn.CheckerboardScale.coupled_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_measured, ``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_fine_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_measured, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_full, ``PEPSProofs.ReadoutBorn.cbCurve_full_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_full, ``PEPSProofs.ReadoutBorn.checkerboardFullSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_full, ``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_fine_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_full, ``PEPSProofs.ReadoutBorn.cbCurve_pull_mean),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square, ``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_measured),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square, ``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_full),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square, ``PEPSProofs.ReadoutBorn.cbCurve_local_of_bound_rows),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square, ``PEPSProofs.ReadoutBorn.cbCurve_ordinary_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square, ``PEPSProofs.ReadoutBorn.checkerboard_local_mean_total),
    (``PEPSProofs.ReadoutBorn.CheckerboardScale.curve_square, ``PEPSProofs.ReadoutBorn.checkerboard_input_mean_no_spectators)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Gaussian curvature with the actual row counts"
