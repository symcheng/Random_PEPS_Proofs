import PEPSProofs.CheckerboardSevenSpliceWhite
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pivot_rotate
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pivot_covariant
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_transfer
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.charge_white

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_rotate, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_twist),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_rotate, ``PEPSProofs.ReadoutBorn.SevenBoundary.sum_twist),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_rotate, ``PEPSProofs.ReadoutBorn.SevenBoundary.focus_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_rotate, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_covariant, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_rotate),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_covariant, ``PEPSProofs.ReadoutBorn.SevenBoundary.turnSite_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.marked_transfer),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_covariant),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge_marked),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_white, ``PEPSProofs.ReadoutBorn.SevenBoundary.pivot_covariant),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.charge_white, ``PEPSProofs.ReadoutBorn.effectWeight)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for a fresh independent gift at any active unobserved sending endpoint"
