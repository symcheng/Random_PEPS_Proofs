import PEPSProofs.CheckerboardSevenActivateGram
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.away_insert
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.product_insert_mean
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.gram_insert_mean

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.away_insert, ``PEPSProofs.ReadoutBorn.SevenBoundary.atSplit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.away_insert, ``PEPSProofs.splitFreshVertex_symm_off_root),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.product_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.away_insert),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.product_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.root_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.product_insert_mean, ``MeasureTheory.integral_mul_const),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gram_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gram_insert_mean, ``PEPSProofs.ReadoutBorn.SevenBoundary.product_insert_mean),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gram_insert_mean, ``PEPSProofs.FrontierFive.Cut.cutGram_apply)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for conditional mean for cut Gram entries with all external labels fixed"
