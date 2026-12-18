import PEPSProofs.CheckerboardSevenBondStrips
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.family_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.orientation_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_codes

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.family_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exists_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.family_budget, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.KernelBudget.mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orientation_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripScores),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orientation_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exactScores),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orientation_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.siteLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orientation_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.directionLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.average_mass),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.direction_mass),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.orientation_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.family_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.StripChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_codes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.strip_checks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_codes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_windows),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_codes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.windows_of_codes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.joint_of_codes, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_free)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Both directions and all twelve laws share a single constant chosen before the torus or the coloring."
