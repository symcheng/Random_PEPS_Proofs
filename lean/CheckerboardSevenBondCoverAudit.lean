import PEPSProofs.CheckerboardSevenBondCover
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.subset
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.receive_single
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_le_uniform
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.free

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.subset, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.unmeasured_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.attach_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.afterSeed_weaken),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_joined),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.both_traced),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_single),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_prices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextSlot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.donor_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.receive_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.receive_single, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_le_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joinedTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_le_uniform, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joined_le_uniform)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for cut covers and their use for arbitrary sharp histories."
