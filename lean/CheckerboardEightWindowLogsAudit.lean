import PEPSProofs.CheckerboardEightWindowLogs
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.log_interval
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_sum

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_interval, ``PEPSProofs.ReadoutBorn.readoutEight_logBounds_enclosed),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_interval, ``PEPSProofs.ReadoutBorn.CheckerboardEight.witness),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_interval, ``PEPSProofs.ReadoutBorn.CheckerboardEight.logTest),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.log_interval),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_bound, ``mul_le_mul_of_nonpos_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_bound, ``mul_le_mul_of_nonneg_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_bound)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: certified logarithm enclosures with signed weights."
