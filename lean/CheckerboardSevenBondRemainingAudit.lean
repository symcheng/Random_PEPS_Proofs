import PEPSProofs.CheckerboardSevenBondRemaining
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.remaining_of_transfers
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.closes_of_remaining
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_remainder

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.remaining_of_transfers, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Transfers),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.remaining_of_transfers, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Remaining),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closes_of_remaining, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Remaining),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closes_of_remaining, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Closes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closes_of_remaining, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Shared),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closes_of_remaining, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Fits.sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closes_of_remaining, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.segment_conditions),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_route),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.closes_of_remaining),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shared_remainder, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Remaining)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the restriction to uncovered segments, retaining the individual inequalities as a sufficient condition."
