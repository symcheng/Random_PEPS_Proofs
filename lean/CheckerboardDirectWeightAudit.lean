import PEPSProofs.CheckerboardDirectWeight
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_power
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.combine
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.fourth_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.second_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.absorb
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.nonroot
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.rootCost_ne_top
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.root
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_measurable
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_mul_ae
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_congr
#print axioms PEPSProofs.ReadoutBorn.CheckerboardDirect.plan_bound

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
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_power, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment, ``PEPSProofs.ReadoutBorn.bornTiltDeletionStep_closed_ae),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment, ``PEPSProofs.ReadoutBorn.bornClosedSiteProbe_rpow_lintegral_le_gamma),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_eq, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.combine, ``PEPSProofs.ReadoutBorn.MixedProbe.interpolate),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.combine, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_power),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.combine, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.fourth_le, ``PEPSProofs.ReadoutBorn.inverseFourth_weakly_decreasing),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.fourth_le, ``PEPSProofs.ReadoutBorn.denseBath_bornGammaMeanMoment_neg_nat),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.nonroot, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.nonroot, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.fourth_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.nonroot, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.second_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.nonroot, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.combine),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.nonroot, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.absorb),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.root, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.root, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.combine),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_measurable, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_mul_ae, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_mul_ae),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_congr, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.plan_bound, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.plan_bound, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.plan_bound, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_mul_ae),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.plan_bound, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.weight_congr),
    (``PEPSProofs.ReadoutBorn.CheckerboardDirect.plan_bound, ``PEPSProofs.ReadoutBorn.gaussianGraph_weightedFresh_lintegral_le)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for direct prefix weights and conditional moments"
