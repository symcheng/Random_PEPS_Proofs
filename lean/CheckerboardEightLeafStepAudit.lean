import PEPSProofs.CheckerboardEightLeafStep
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_gamma
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_step
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_plan
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leafBase),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leafPremium),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants, ``PEPSProofs.ReadoutBorn.readoutGammaSecond),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_gamma, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_gamma, ``PEPSProofs.ReadoutBorn.CheckerboardNine.negative_second),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_step, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_gamma),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_step, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_constants),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_step, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_step, ``PEPSProofs.ReadoutBorn.CheckerboardNine.contactCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_plan, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_step),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_plan, ``PEPSProofs.ReadoutBorn.bornTiltDeletionPlan_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_plan, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.cost_adjusted),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral, ``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_plan),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral, ``PEPSProofs.ReadoutBorn.CheckerboardNine.contact_budget),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.degree_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral, ``PEPSProofs.ReadoutBorn.readoutEight_earlierDegree_pos_of_support_subset),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_congr_off),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_lintegral),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.leaf_integral, ``PEPSProofs.ReadoutBorn.bornSupportExteriorDensity_measurable)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 leaf integration with the true exterior density"
