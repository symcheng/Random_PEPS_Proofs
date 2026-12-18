import PEPSProofs.CheckerboardSevenSpliceProduct
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rows_left
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rows_right
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_union
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.net_union_energy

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_left, ``PEPSProofs.ReadoutBorn.SevenBoundary.joinedRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_left, ``Equiv.piFinsetUnion_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_right, ``PEPSProofs.ReadoutBorn.SevenBoundary.joinedRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rows_right, ``Equiv.piFinsetUnion_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.field_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.merge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.feed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.combineRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.emission),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.net_union_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the exact energy under a cut into two pieces"
