import PEPSProofs.CheckerboardNineReduction
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.core_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_of_dimer
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_dimer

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.core_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_exterior),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.core_pair, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.core_pair, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.exterior_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.seed_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.after_square),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.ordinary_perimeter),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.seedCost_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_of_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.chosen_core),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_of_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.core_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_inverse),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.inverse_of_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.joint_of_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardNine.seedCost_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 reduction to the actual dimer integrals"
