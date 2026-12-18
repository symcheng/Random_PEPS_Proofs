import PEPSProofs.CheckerboardSevenOpenMoment
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.moment_le_columns
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.integrate_sum
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.by_output
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.moment_split
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.by_site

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_le_columns, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_all),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_le_columns, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.integrate_sum, ``MeasureTheory.lintegral_finsetSum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.integrate_sum, ``MeasureTheory.lintegral_const_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.by_output, ``PEPSProofs.ReadoutBorn.SevenBoundary.integrate_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.by_output, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.by_output, ``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_bound),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.moment_split, ``MeasureTheory.lintegral_prod),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.by_site, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.by_site, ``PEPSProofs.ReadoutBorn.SevenBoundary.integrate_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.by_site, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for integration over independent sites and finite open assignments"
