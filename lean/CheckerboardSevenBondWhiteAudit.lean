import PEPSProofs.CheckerboardSevenBondWhite
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.white_step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.white_sender
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.white_cover
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_step, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteOutside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_step, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteOutside),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_sender, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outstanding_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_sender),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_cover, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Cover.receive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_sender),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_cover),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.white_receive, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sendTo)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for commuting a black singleton through any number of nonadjacent white sites."
