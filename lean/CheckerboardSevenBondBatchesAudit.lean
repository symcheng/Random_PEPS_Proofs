import PEPSProofs.CheckerboardSevenBondBatches
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode_sound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.check_code
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_groups
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.batch_example
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_groups
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tight_word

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode_sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode_sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.costTest_sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode_sound, ``PEPSProofs.ReadoutBorn.readoutEightWindowValid),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode_sound, ``PEPSProofs.ReadoutBorn.readoutEightWindowFree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.check_code, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.check_code, ``PEPSProofs.ReadoutBorn.readoutEight_shapeCheckRange_sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode_sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.check_code),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SevenWindowChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.batch_example, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.testCode),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.batch_example, ``PEPSProofs.ReadoutBorn.readoutEightShapeCheckRange),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_groups),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonCounts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tight_word, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowQ)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for All codes, both phases and the exact joint guarantee after checking the 27 groups."
