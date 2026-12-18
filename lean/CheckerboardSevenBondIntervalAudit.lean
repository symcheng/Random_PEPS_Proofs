import PEPSProofs.CheckerboardSevenBondInterval
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.logInterval_sound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.roundBelow_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityFloor_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.logBelow_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.logTermBelow_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPairQ_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ_example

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logInterval_sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.logInterval),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logInterval_sound, ``PEPSProofs.ReadoutBorn.readoutEight_logBounds_enclosed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logInterval_sound, ``Int.zpow_log_le_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.roundBelow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.roundBelow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.roundBelow_le, ``Int.floor_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityFloor_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.roundBelow_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityFloor_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityFloor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logBelow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityFloor_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logBelow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.logInterval_sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logBelow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.roundBelow_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logBelow_le, ``Real.log_le_log),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logTermBelow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.logInterval_sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logTermBelow_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.roundBelow_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.logTermBelow_le, ``PEPSProofs.ReadoutBorn.readoutEight_scaleInterval_enclosed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.logBelow_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityQ_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPairQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPairQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPairQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPairQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ_example, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripQ)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Directed rational bounds for signed logarithms and the exact two-orientation strip scores."
