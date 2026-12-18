import PEPSProofs.CheckerboardSevenBondDrift
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shift_opposite
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cancels
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_cancels
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stencil_indices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_blank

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shift_opposite, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.whiteSite_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shift_opposite, ``PEPSProofs.ReadoutBorn.CheckerboardNine.stripShift),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cancels, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shift_opposite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cancels, ``PEPSProofs.ReadoutBorn.CheckerboardNine.strip_shift),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cancels, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_cancels, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_cancels),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_cancels, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stencil_indices, ``PEPSProofs.ReadoutBorn.readoutEightWindowSymmetry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stencil_indices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.driftAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowTable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowChange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_blank, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_blank, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.changeStrip),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_blank, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowChange)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for horizontal and vertical cancellation for the two retained orientations"
