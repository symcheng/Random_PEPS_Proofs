import PEPSProofs.CheckerboardSevenActivateMean
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.sum_mean
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.re_mean
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.root_mean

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.HasMean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.sum_mean, ``MeasureTheory.integral_finsetSum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.re_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.HasMean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.re_mean, ``integral_re),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.root_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.root_mean, ``PEPSProofs.ReadoutBorn.activeGram_weightedRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.root_mean, ``PEPSProofs.ReadoutBorn.effectWeight_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.root_mean, ``PEPSProofs.ReadoutBorn.sum_effectWeight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.root_mean, ``QICLean.ComplexGaussian.memLp_coordinate_mul_conj),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.root_mean, ``QICLean.ComplexGaussian.integral_coordinate_mul_conj)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for complex Gaussian covariance for a sharp or unmeasured activation"
