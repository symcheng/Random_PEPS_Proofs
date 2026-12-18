import PEPSProofs.CheckerboardEightVerified
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.small_checked
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.component
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.joint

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.small_checked, ``PEPSProofs.ReadoutBorn.CheckerboardEight.SmallChecked),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component, ``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component, ``PEPSProofs.ReadoutBorn.CheckerboardEight.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component, ``PEPSProofs.ReadoutBorn.CheckerboardEight.small_checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint, ``PEPSProofs.ReadoutBorn.CheckerboardEight.joint_of_window),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint, ``PEPSProofs.ReadoutBorn.CheckerboardEight.window_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint, ``PEPSProofs.ReadoutBorn.CheckerboardEight.checked),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.joint, ``PEPSProofs.ReadoutBorn.CheckerboardEight.small_checked)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the D ≥ 8 binary checkerboard sampling theorem."
