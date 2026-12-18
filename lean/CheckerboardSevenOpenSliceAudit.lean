import PEPSProofs.CheckerboardSevenOpenSlice
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.weight_nonneg
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.weight_sum
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.slice_unit
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.slice_scaled
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.slice_live
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.live_exists
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.slice_bound
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.split_all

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.weight_nonneg, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.weight_sum, ``PEPSProofs.ReadoutBorn.SevenBoundary.part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.weight_sum, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_scaled, ``PEPSProofs.ReadoutBorn.SevenBoundary.part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_scaled, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_scaled, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_live, ``PEPSProofs.ReadoutBorn.SevenBoundary.live),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_live, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_live, ``PEPSProofs.ReadoutBorn.SevenBoundary.part),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.live_exists, ``PEPSProofs.ReadoutBorn.SevenBoundary.live),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.slice_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.weight_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_all, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice_live),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_all, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice_bound),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_all, ``PEPSProofs.ReadoutBorn.SevenBoundary.slice_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_all, ``PEPSProofs.ReadoutBorn.SevenBoundary.live_exists)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for successive coordinate slices of a purified boundary"
