import PEPSProofs.CheckerboardEightWindow
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.log_all
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.window_batch
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.windows_checked
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.window_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_all, ``PEPSProofs.ReadoutBorn.CheckerboardEight.logTest),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_batch, ``PEPSProofs.ReadoutBorn.readoutEightShapeCheckRange),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_batch, ``PEPSProofs.ReadoutBorn.CheckerboardEight.windowTest),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.windows_checked, ``PEPSProofs.ReadoutBorn.CheckerboardEight.checked_of_batches),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.windows_checked, ``PEPSProofs.ReadoutBorn.CheckerboardEight.window_batch),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_checks),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.log_all),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.windows_checked)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: twelve log intervals and two sets of 19683 ternary words."
