import PEPSProofs.CheckerboardSevenRouteRegroup
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.labels_outside
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_integral
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.aligned_front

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.labels_outside, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_input),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.labels_outside, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_else),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.labels_outside),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_bond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.sides_unique),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.outer_sides),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.scaleAt_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_front, ``PEPSProofs.ReadoutBorn.SevenBoundary.stockedPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_front, ``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.aligned_front, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontPair)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Regroup the original boundary into two independent stocks of incoming links"
