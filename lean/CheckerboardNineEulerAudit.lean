import PEPSProofs.CheckerboardNineEuler
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.lift_euler
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.holes_outside
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.filled_connected
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.filled_perimeter
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.euler_fill
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.filled_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.lift_euler, ``PEPSProofs.ReadoutBorn.exists_injective_torus_box_lift_with_coordinates),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.lift_euler, ``PEPSProofs.ReadoutBorn.readoutEight_eulerHole_le_of_planarEuler),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.lift_euler, ``PEPSProofs.ReadoutBorn.readoutEight_planarEuler_add_holes_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_perimeter, ``PEPSProofs.ReadoutBorn.CheckerboardNine.holes_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_perimeter, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_perimeter, ``PEPSProofs.ReadoutBorn.readoutEight_boundary_union_add_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.euler_fill, ``PEPSProofs.ReadoutBorn.CheckerboardNine.holes_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.euler_fill, ``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_perimeter),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_size, ``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_perimeter),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_size, ``PEPSProofs.ReadoutBorn.CheckerboardNine.holes_outside),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler, ``PEPSProofs.ReadoutBorn.CheckerboardNine.euler_fill),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler, ``PEPSProofs.ReadoutBorn.CheckerboardNine.lift_euler),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler, ``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_connected),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.isolated_euler, ``PEPSProofs.ReadoutBorn.CheckerboardNine.filled_size)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 Euler correction after filling isolated holes"
