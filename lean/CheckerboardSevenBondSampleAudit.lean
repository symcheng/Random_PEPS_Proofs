import PEPSProofs.CheckerboardSevenBondSample
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_coefficients
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_markedActivity
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_magnitude
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.magnitude_inside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tilt_properties
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_eq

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_coefficients, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_coefficients, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteEntry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_coefficients, ``PEPSProofs.ReadoutBorn.weightedGram),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_coefficients, ``PEPSProofs.measurable_gaussianGraphRows),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_coefficients),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_markedActivity, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_markedActivity, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_markedActivity, ``Finset.measurable_fun_prod),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_markedActivity, ``Finset.measurable_fun_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_magnitude, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_markedActivity),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.measurable_magnitude, ``Complex.measurable_re),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.magnitude_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.markedActivity_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.magnitude_inside, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.magnitude),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilt_properties, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornTilt_localize),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilt_properties, ``PEPSProofs.ReadoutBorn.gaussianGraph_bornTiltWeight_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tilt_properties, ``PEPSProofs.ReadoutBorn.measurable_gaussianGraph_bornTiltWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_ratios),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_eq, ``PEPSProofs.ReadoutBorn.contraction_sharp_eq_bornDefect),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_eq, ``PEPSProofs.ReadoutBorn.contraction_empty_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.contribution_eq, ``ENNReal.ofReal_mul)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Gaussian observables, support, unit exterior mass and ratio factorization."
