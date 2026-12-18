import PEPSProofs.CheckerboardNineDimerPairs
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.first_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.pair_base
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.pair_quarter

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.first_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.small_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.first_pair, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_swap),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pair_base, ``PEPSProofs.ReadoutBorn.CheckerboardNine.large_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pair_base, ``PEPSProofs.ReadoutBorn.CheckerboardNine.first_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.reduce_to_nine),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.pair_base),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pair_quarter, ``PEPSProofs.ReadoutBorn.CheckerboardNine.pair)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for all 27 paired inverse charges in the independent D = 9 sampling profile"
