import PEPSProofs.CheckerboardSevenBondPacking
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_free
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_row
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_translate
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.row_total
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_total
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_le_log
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_lower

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_free, ``PEPSProofs.ReadoutBorn.readoutEight_torusWord_eq_free_of_not_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_free, ``PEPSProofs.ReadoutBorn.CheckerboardNine.oriented),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_strip),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_observe),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_alternates),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_row, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.realizable_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_family),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.realize_row),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strips_unique),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_translate, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_translate, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.row_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_translate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.row_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.row_total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packing_total, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packingLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_le_log, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.oriented_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_le_log, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_le_log, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.floor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_lower, ``PEPSProofs.ReadoutBorn.card_readoutEightActiveWindows_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam_lower, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seam)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for A packing has exponential mass at most one. Translation sums and seam charges are explicit."
