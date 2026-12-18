import PEPSProofs.CheckerboardSevenBondShort
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.move_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.empty_of_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.paid_recipient
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.empty_of_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Outstanding),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.empty_of_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.empty_of_size, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.paid_recipient, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.paid_recipient, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.settled),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Outstanding),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.empty_of_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sendTo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_sender),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.paid_recipient),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.empty_of_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_size),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.short_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for all segments of at most two vertices ending in a positive receipt."
