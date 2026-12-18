import PEPSProofs.CheckerboardSevenBondMoves
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_self
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.move_pending
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.move_charge
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.dimer_index
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.move_exists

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_self, ``PEPSProofs.ReadoutBorn.supportDegree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_self, ``Finset.filter_insert),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_pending, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_pending, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_shrink),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_pending, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pending_send),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_capacity, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_charge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_send),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_charge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.potential_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_charge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_charge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operationCharge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dimer_index, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.opened_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.dimer_index, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deg_add),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.dimer_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move.pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move.dark),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.Move.light),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.move_exists, ``PEPSProofs.ReadoutBorn.CheckerboardSevenAddedBlock)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for reverse steps realizing the binary gift schedule"
