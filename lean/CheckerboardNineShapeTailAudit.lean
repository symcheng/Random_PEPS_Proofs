import PEPSProofs.CheckerboardNineShapeTail
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.seam_one
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.mass_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.fixed_size
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.tail_of_decay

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.mass_bound, ``PEPSProofs.ReadoutBorn.readoutEight_polygonMass_sum_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.mass_bound, ``PEPSProofs.ReadoutBorn.checkerboard_polygon_tight),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fixed_size, ``PEPSProofs.ReadoutBorn.CheckerboardNine.charge_of_decay),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.fixed_size, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mass_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.tail_of_decay, ``PEPSProofs.BiasConstant.uniform_tail),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.tail_of_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.seam_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.tail_of_decay, ``PEPSProofs.ReadoutBorn.readoutExterior_sum_le_rooted_torus_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.tail_of_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.charge_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.tail_of_decay, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fixed_size)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 uniformly summable geometric charges outside the measurement ball"
