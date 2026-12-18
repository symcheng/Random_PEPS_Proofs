import PEPSProofs.CheckerboardSevenBondRestriction
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlots_fixed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin_fixes
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_deleteSlots
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_restrict
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_restrict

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlots_fixed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot_fixed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin_fixes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlots_fixed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin_fixes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin_fixes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.inactiveSlots),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_deleteSlots, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_delete_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_deleteSlots),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_fill),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin_fixes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_full),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops_restrict),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin_fixes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_restrict, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the eight-label restriction formula for every free subset."
