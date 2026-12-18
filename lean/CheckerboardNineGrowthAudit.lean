import PEPSProofs.CheckerboardNineGrowth
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.after_square

#print axioms PEPSProofs.ReadoutBorn.readoutEight_torus_after_square
#print axioms PEPSProofs.ReadoutBorn.readoutEight_torus_plaquette_prefix
#print axioms PEPSProofs.ReadoutBorn.readoutEight_torus_core_order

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.after_square, ``PEPSProofs.ReadoutBorn.readoutEight_torus_after_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.after_square, ``PEPSProofs.ReadoutBorn.readoutEight_complete_core),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.after_square, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.exists_append),
    (``PEPSProofs.ReadoutBorn.readoutEight_torus_after_square, ``PEPSProofs.ReadoutBorn.ReadoutEightPlaquette.in_neighborhood_ab),
    (``PEPSProofs.ReadoutBorn.readoutEight_torus_after_square, ``PEPSProofs.ReadoutBorn.ReadoutEightPlaquette.grow),
    (``PEPSProofs.ReadoutBorn.readoutEight_torus_after_square, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.exists_append),
    (``PEPSProofs.ReadoutBorn.readoutEight_torus_plaquette_prefix, ``PEPSProofs.ReadoutBorn.readoutEight_torus_after_square),
    (``PEPSProofs.ReadoutBorn.readoutEight_torus_plaquette_prefix, ``PEPSProofs.ReadoutBorn.ReadoutEightPlaquette.seed),
    (``PEPSProofs.ReadoutBorn.readoutEight_torus_plaquette_prefix, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.exists_append),
    (``PEPSProofs.ReadoutBorn.readoutEight_torus_core_order, ``PEPSProofs.ReadoutBorn.readoutEight_torus_plaquette_prefix)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 ordinary order after the square"
