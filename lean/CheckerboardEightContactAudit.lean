import PEPSProofs.CheckerboardEightContact
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_eight
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.conditional_fourth
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_single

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_eight, ``PEPSProofs.ReadoutBorn.inverseFourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.conditional_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.conditional_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.fourth_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.conditional_fourth, ``PEPSProofs.ReadoutBorn.inverseFourth_one_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed, ``PEPSProofs.ReadoutBorn.CheckerboardEight.conditional_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed, ``PEPSProofs.ReadoutBorn.gaussianGraph_weightedFresh_lintegral_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed, ``PEPSProofs.ReadoutBorn.bornTiltDeletionWeight_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed, ``PEPSProofs.splitFreshVertex_symm_off_root),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_single, ``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_single, ``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_eight),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_single, ``PEPSProofs.ReadoutBorn.readoutEight_earlierLegs),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_single, ``PEPSProofs.ReadoutBorn.readoutEightEarlierDegree_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 fourth moment for a closed leg"
