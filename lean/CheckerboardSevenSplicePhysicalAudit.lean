import PEPSProofs.CheckerboardSevenSplicePhysical
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.physical_at
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_vanish
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.launch_vanish
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pivot
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pivot_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pivot_energy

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.physical_at, ``PEPSProofs.ReadoutBorn.SevenBoundary.physicalOrder),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.physical_at, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowSlot),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_vanish, ``PEPSProofs.ReadoutBorn.SevenBoundary.net),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_vanish, ``TNLean.PEPS.graphOpenRegionNetwork_eq_sum_internal),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_vanish, ``Finset.prod_eq_zero),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.launch_vanish, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.launch_vanish, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_vanish),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.launch_vanish, ``PEPSProofs.ReadoutBorn.SevenBoundary.physical_at),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pivot, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pivot, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_focus),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pivot, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.focus_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch_vanish),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.focus_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch_vanish)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the two physical rows of an active sender and the exact retained norm"
