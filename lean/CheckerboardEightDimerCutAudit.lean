import PEPSProofs.CheckerboardEightDimerCut
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.mark_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.dim_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.dimer_of_active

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.mark_le, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mark),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_le, ``PEPSProofs.ReadoutBorn.CheckerboardEight.mark_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_le, ``Nat.pow_le_pow_left),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.mark_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_eight),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.weaken),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.fourth_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.inactivePartner_closedLegs),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.dim_eight),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.off_ball),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.weaken),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound, ``PEPSProofs.ReadoutBorn.CheckerboardEight.charge_inactive),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mark_inter),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardEight.active_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardEight.inactive_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.dimer_of_active, ``PEPSProofs.ReadoutBorn.CheckerboardEight.pay_pair)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 pair bound on both sides of the ball boundary"
