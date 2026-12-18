import PEPSProofs.CheckerboardSevenBondKernel
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.free_compatible
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_free
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.next_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.min_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.min_free
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_exp
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_free
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.end_transfer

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatibleSet),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.agrees),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatibleSet),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_compatible, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.agrees),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_compatible),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.total),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.next_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.next_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.next_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.next_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.next_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatible_nonempty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_exp, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_exp, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_exp, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripKernel.height),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_free, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.end_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.end_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.minProbability),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.end_transfer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextProbability)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Exact positive alternating kernels, including the conditional minimum and transfer inequality."
