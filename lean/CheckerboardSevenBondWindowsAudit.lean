import PEPSProofs.CheckerboardSevenBondWindows
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_stats
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_law
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_score
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.active_score
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_checks
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_codes
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_stats, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.occupied),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_stats, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_stats, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_stats, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.eulerAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_law, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_stats),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_law, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.WindowChecks.strip),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_law, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_score, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_law),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_score, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_stats),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_score, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_tile),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_score, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_blank),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_score, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_score, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.WindowChecks.bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_score, ``PEPSProofs.ReadoutBorn.card_readoutEightActiveWindows_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_score, ``PEPSProofs.ReadoutBorn.readoutEight_torusWord_valid),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_score, ``PEPSProofs.ReadoutBorn.readoutEight_torusWord_eq_free_of_not_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_spinAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_localLaw),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_occupied),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_eulerAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.drift_cancels),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.core_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.window_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ShapeChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_codes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.CodeChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_codes, ``PEPSProofs.ReadoutBorn.readoutEight_wordDecode_code),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_codes, ``PEPSProofs.ReadoutBorn.readoutEightWindowFree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_checks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.shape_checks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.WindowChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.RoutedCuts)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the D=7 local window criterion and its conditional transfer to both sampling protocols"
