import PEPSProofs.CheckerboardNineClosed
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.negative_second
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.closed_shape
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.closed_moment
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.contact_plan
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.contact_budget
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.contacts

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.negative_second, ``PEPSProofs.ReadoutBorn.denseBath_bornGammaMeanMoment_neg_nat),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.negative_second, ``PEPSProofs.ReadoutBorn.readoutGammaSecond_decreasing),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.closed_moment, ``PEPSProofs.ReadoutBorn.CheckerboardNine.closed_shape),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.closed_moment, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.contact_plan, ``PEPSProofs.ReadoutBorn.CheckerboardNine.closed_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.contact_plan, ``PEPSProofs.ReadoutBorn.bornTiltDeletionPlan_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.contact_plan, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.cost_adjusted),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.contact_budget, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.Budget.block),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.contacts, ``PEPSProofs.ReadoutBorn.CheckerboardNine.contact_plan),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.contacts, ``PEPSProofs.ReadoutBorn.CheckerboardNine.contact_budget)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 weighted singleton deletion"
