import PEPSProofs.CheckerboardSevenBondTable
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup00
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup01
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup02
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup03
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup04
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup05
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup06
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup07
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup08
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup09
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup10
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup11
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup12
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup13
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup14
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup15
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup16
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup17
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup18
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup19
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup20
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup21
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup22
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup23
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup24
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup25
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup26
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_windows
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_after_windows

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup00, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup01, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup02, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup03, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup04, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup05, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup06, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup07, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup08, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup09, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup10, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup11, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup12, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup13, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup14, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup15, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup16, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup17, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup18, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup19, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup20, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup21, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup22, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup23, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup24, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup25, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup26, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.groupChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup00),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup01),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup02),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup03),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup04),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup05),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup06),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup07),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup08),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup09),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup10),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup11),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup12),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup13),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup14),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup15),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup16),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup17),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup18),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup19),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup20),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup21),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup22),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup23),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup24),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup25),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windowGroup26),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.all_window_groups),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_groups),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SevenWindowChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_after_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_certificate),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_after_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seven_windows),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_after_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_after_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.PolygonCounts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_after_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Full D=7 window enumeration and the remaining joint-theorem hypotheses."
