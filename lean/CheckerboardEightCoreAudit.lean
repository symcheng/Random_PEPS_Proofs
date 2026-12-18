import PEPSProofs.CheckerboardEightCore
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.core_edges
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.core_edges, ``PEPSProofs.ReadoutBorn.readoutEight_boundary_core_add_leaves),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.core_edges, ``PEPSProofs.ReadoutBorn.supportBoundaryCount_add_twice_internal),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.core_edges, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardEight.start_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardEight.core_edges),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardEight.ordinary_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardEight.core_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardEight.startCost_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 conditional core and exact leaf correction"
