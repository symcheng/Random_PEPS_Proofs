import PEPSProofs.CheckerboardSevenPointEdges
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_bond
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_input
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_else
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_distinct
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_zero
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.registered_separate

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_bond, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_input, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_input, ``Function.Injective.extend_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_else, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_else, ``Function.extend_apply'),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_bond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_input),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_distinct, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rim),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_else),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_disjoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_clear),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_separate, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_separate, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.registered_separate, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for filling precisely the occupied input slots on the true graph boundary"
