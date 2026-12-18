import PEPSProofs.CheckerboardSevenBondDeletion
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_symm
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_length
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_fixed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_left
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_right
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete_pair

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_symm, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_symm, ``Equiv.mul_swap_eq_swap_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_length, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_length, ``PEPSProofs.ReadoutBorn.wickLength_remove_label),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_fixed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_left, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_left, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_left, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_right, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_symm),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_right, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_right, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_length),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete, ``PEPSProofs.ReadoutBorn.wickSpinLength_add_orbitCount),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_right),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_length)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the deletion of one uncrossed label at each end of a bond."
