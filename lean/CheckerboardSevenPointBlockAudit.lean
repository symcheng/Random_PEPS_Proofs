import PEPSProofs.CheckerboardSevenPointBlock
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_powers
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_count
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_initial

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers, ``PEPSProofs.ReadoutBorn.SevenBoundary.no_loop),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers, ``PEPSProofs.ReadoutBorn.SevenBoundary.middle),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_count, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_count, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_card),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.initial),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_powers),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_initial, ``PEPSProofs.ReadoutBorn.SevenBoundary.start_distinct)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the actual singleton block and the initial segment with its bond count"
