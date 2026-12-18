import PEPSProofs.CheckerboardSevenActivateJensen
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.inverse_support
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.ofReal_mean_bound
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.inverse_mean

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_support, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_support, ``one_add_mul_self_le_rpow_one_add),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ofReal_mean_bound, ``MeasureTheory.ofReal_integral_eq_lintegral_ofReal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_support),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.ofReal_mean_bound),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_mean, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_mean, ``MeasureTheory.integral_eq_zero_iff_of_nonneg)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for inverse moment Jensen for integrable energies with no strict positivity assumption"
