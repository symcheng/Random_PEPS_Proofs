import PEPSProofs.CheckerboardEightWindowScore
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_argument
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.site_arguments
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.log_part
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.score_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.local_of_checks
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_checks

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_argument, ``PEPSProofs.ReadoutBorn.CheckerboardEight.argument),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_argument, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leafBase),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_argument, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leafPremium),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_argument, ``Real.log_pow),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_arguments, ``PEPSProofs.ReadoutBorn.CheckerboardEight.argument),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.site_arguments, ``PEPSProofs.ReadoutBorn.CheckerboardEight.qSite),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_part, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_argument),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_part, ``PEPSProofs.ReadoutBorn.CheckerboardEight.site_arguments),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_part, ``PEPSProofs.ReadoutBorn.CheckerboardEight.exactTerm),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.log_part, ``PEPSProofs.ReadoutBorn.CheckerboardEight.logPart),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_eq, ``PEPSProofs.ReadoutBorn.CheckerboardEight.log_part),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_eq, ``PEPSProofs.ReadoutBorn.CheckerboardEight.score),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_eq, ``PEPSProofs.ReadoutBorn.CheckerboardEight.constantPart),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.local_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardEight.upper_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.local_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardEight.rounded_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.local_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardEight.score_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardEight.local_of_checks),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_local),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_checks, ``PEPSProofs.ReadoutBorn.CheckerboardEight.potential_free)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: exact normalization and outward rounding of every word."
