import PEPSProofs.CheckerboardNineLeaves
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_constants
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.paired_of_core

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_constants, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leafPrice),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_constants),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.degree_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral, ``PEPSProofs.ReadoutBorn.readoutEight_earlierDegree_pos_of_support_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_congr_off),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.negative_second),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_integral),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_pair, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_constants),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.paired_of_core, ``PEPSProofs.ReadoutBorn.CheckerboardNine.leaf_pair)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 leaf pair on the actual exterior"
