import PEPSProofs.CheckerboardEightTerm
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.term_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.term_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.paired),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.term_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.term_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.neighborhood_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.term_bound, ``ENNReal.ofReal_mul),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.term_bound, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.term)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 weighted term from two inverse ratios on one sample"
