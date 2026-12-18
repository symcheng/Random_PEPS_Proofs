import PEPSProofs.CheckerboardSevenRouteDeposit
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.edge_fresh
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.arrival_exterior
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.old_labels
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.edge_fresh, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.edge_fresh, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.edge_fresh, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_exterior, ``PEPSProofs.ReadoutBorn.SevenBoundary.addArrival),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_exterior, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_exterior, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_exterior, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.old_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_bond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.old_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_input),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.old_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_else),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.old_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_input),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_reverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels, ``PEPSProofs.ReadoutBorn.SevenBoundary.deposit)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Update labels on precisely one fresh joining edge"
