import PEPSProofs.CheckerboardSevenBondSeedBall
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_contact
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_fourth
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.ratio_fourth
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_power_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_moment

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_contact, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.contactCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_contact, ``PEPSProofs.ReadoutBorn.readoutEightClosedLegs_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_contact, ``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_contact),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardNine.square_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.append),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_inactive),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ratio_fourth, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ratio_fourth, ``PEPSProofs.ReadoutBorn.contraction_sharp_eq_bornDefect),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ratio_fourth, ``PEPSProofs.ReadoutBorn.deletionForwardRatio),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_power_bound, ``ENNReal.rpow_le_one),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_power_bound, ``ENNReal.rpow_le_rpow_of_exponent_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_moment, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_moment, ``PEPSProofs.ReadoutBorn.readoutCut_bound_of_all_exterior_weights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_moment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_moment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ratio_fourth),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_moment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_power_bound)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the sharp history conditional moment of the inactive-corner seed."
