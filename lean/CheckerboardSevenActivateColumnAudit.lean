import PEPSProofs.CheckerboardSevenActivateColumn
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.column_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_mean
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_bound
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.column_insert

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_gram, ``Complex.mul_conj),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_gram, ``Complex.normSq_eq_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.gram_insert_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.re_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.inverse_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert_bound),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert, ``PEPSProofs.gaussianGraphSplit_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_insert, ``MeasureTheory.lintegral_prod)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for conditional Jensen on one site of the genuine graph column"
