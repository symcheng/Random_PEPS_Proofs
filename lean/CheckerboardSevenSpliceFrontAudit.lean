import PEPSProofs.CheckerboardSevenSpliceFront
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.carry_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.carry_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.carry_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.carry_moment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.marked_union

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.carry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_norm, ``EuclideanSpace.norm_sq_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.carry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.overlay_sorted),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.frontier),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.receiving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.carry_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.carry_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.carry_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.hold_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.marked_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_union_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.marked_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.carry_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.marked_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.launch)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the actual marked frontier with one independent graph per side"
