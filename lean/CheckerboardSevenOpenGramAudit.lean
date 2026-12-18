import PEPSProofs.CheckerboardSevenOpenGram
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.gram_by_column
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_split
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.norm_by_row
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.inactive_split
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.tagged_sum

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gram_by_column, ``Real.sq_sqrt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.gram_by_column),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_split, ``PEPSProofs.ReadoutBorn.readoutGaussian_inverse_covariance_jensen),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.norm_by_row, ``Real.sq_sqrt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.norm_by_row, ``EuclideanSpace.norm_sq_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.norm_by_row),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.inactive_split, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_finset_jensen),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.tagged_sum, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice_scaled)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for column covariances and identity rows at a single edge"
