import PEPSProofs.CheckerboardSevenOpenShared
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.afterSeed_charge
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.shared_of_charge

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.afterSeed_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.afterSeed_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.traced_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.afterSeed_charge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.afterSeed_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_of_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.afterSeed_charge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_of_charge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.shared_of_charge, ``PEPSProofs.ReadoutBorn.SevenBoundary.charge)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the common D=7 segment and the unallocated product bound"
