import PEPSProofs.CheckerboardEightComponent
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.allowed_color
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.shape_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.allowed_color, ``PEPSProofs.ReadoutBorn.CheckerboardEight.permitted),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.allowed_color, ``PEPSProofs.ReadoutBorn.CheckerboardEight.color),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.shape_pos, ``PEPSProofs.ReadoutBorn.CheckerboardEight.price_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.shape_pos, ``Real.exp_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardEight.chosen_core),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardEight.price_activity),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardEight.allowed_color),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.connected_of_mem_exteriorRootComponents),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.term_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardEight.term_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardEight.startCost_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.component_of_tables, ``PEPSProofs.ReadoutBorn.CheckerboardEight.price_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 single-component estimate from the two finite tests"
