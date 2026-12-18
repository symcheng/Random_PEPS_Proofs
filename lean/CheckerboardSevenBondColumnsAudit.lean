import PEPSProofs.CheckerboardSevenBondColumns
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.stateIndex_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_choices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.index_choice
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_choices
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_states
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_index
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictedWeight_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.endQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stateIndex_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.columnNumber),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.stateIndex_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stateIndex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_choices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.choices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_choices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stateFits),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_choices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.agrees),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_choices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.compatibleSet),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.index_choice, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_choices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.index_choice, ``Equiv.symm_apply_apply),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_choices, ``Finset.sum_bij'),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_choices, ``List.sum_toFinset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_choices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_choices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_choices, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.index_choice),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_states, ``Equiv.sum_comp),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_states, ``List.sum_toFinset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_index, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stateIndex_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_index, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.letterWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_index, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_states),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictedWeight_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_choices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictedWeight_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictedWeight_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictedWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_pos, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.letterWeight_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictedWeight_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.endQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_choices),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.entry_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.endQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowWeight_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast, ``div_div_div_cancel_right₀),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.nextProbability)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Binary states in table order, admissible observations and cancellation of the first normalizer."
