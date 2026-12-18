import PEPSProofs.CheckerboardNineInactive
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.off_ball
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_end
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.mark_inter
#print axioms PEPSProofs.ReadoutBorn.CheckerboardNine.pay_inactive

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
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.off_ball, ``PEPSProofs.ReadoutBorn.deletionExteriorWeight_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.off_ball, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_end, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.inactivePartner_closedLegs),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_end, ``PEPSProofs.ReadoutBorn.CheckerboardNine.fourth_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_end, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Fourth.off_ball),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_end, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mark),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.mark_inter, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.sites),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.mark_inter, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mark),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pay_inactive, ``PEPSProofs.ReadoutBorn.CheckerboardNine.inactive_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardNine.pay_inactive, ``PEPSProofs.ReadoutBorn.CheckerboardNine.Paid.mono)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 9 bonds leaving the ball"
