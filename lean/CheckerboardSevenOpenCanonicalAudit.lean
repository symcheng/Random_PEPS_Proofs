import PEPSProofs.CheckerboardSevenOpenCanonical
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.swapOpen_apply
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.swap_labels
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.swap_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.column_eq
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_zero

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swapOpen_apply, ``PEPSProofs.ReadoutBorn.SevenBoundary.swapOpen),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swapOpen_apply, ``PEPSProofs.ReadoutBorn.splitDimerBoundary),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swapOpen_apply, ``Equiv.swap_apply_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swap_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.swapOpen_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swap_labels, ``PEPSProofs.ReadoutBorn.seedBoundaryEquiv),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swap_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_amplitude),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swap_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.swap_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.swap_norm, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.relabel_law),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_eq, ``PEPSProofs.ReadoutBorn.SevenBoundary.swap_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.column_eq, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_columns),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ratio_of_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.column_eq)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for replacement of every open input by a single deterministic column"
