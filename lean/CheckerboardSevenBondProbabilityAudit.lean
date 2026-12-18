import PEPSProofs.CheckerboardSevenBondProbability
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.le_lowerFold
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.minimumQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tripletQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityQ_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.probability_examples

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.le_lowerFold, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lowerFold),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.le_lowerFold, ``Rat.cast_min),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.minimumQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.minimumQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.le_lowerFold),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.minimumQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.minimumQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.index_choice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.minimumQ_cast, ``Finset.le_inf'),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tripletQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.minimumQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tripletQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_free),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tripletQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tripletQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityQ_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tripletQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityQ_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.min_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tripletQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripLog_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.exactScores),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.probability_examples, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.probabilityQ)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Exact rational infimum over compatible left columns and two cross-checked regression values."
