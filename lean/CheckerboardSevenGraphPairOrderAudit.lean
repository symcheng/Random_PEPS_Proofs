import PEPSProofs.CheckerboardSevenGraphPairOrder
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_reindex
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_order
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_family_order
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_vacuum
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_link
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_links
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_reindex, ``PEPSProofs.ReadoutBorn.SevenBoundary.raw_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_reindex, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_reindex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.pull_twice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.rename_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.rename_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_arrayMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_vacuum, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_vacuum, ``PEPSProofs.ReadoutBorn.SevenBoundary.family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_vacuum, ``PEPSProofs.ReadoutBorn.SevenBoundary.vacuum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_link, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_link, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_link, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_arrayMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_links, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_links, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_twoLinks),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_links, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_arrayMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_family_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_vacuum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_links),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays, ``PEPSProofs.ReadoutBorn.SevenBoundary.zero_array),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays, ``PEPSProofs.ReadoutBorn.SevenBoundary.one_array),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_arrays, ``PEPSProofs.ReadoutBorn.SevenBoundary.two_array)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for invariance under reordering independent incoming edges at the black endpoint"
