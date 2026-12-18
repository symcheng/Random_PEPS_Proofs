import PEPSProofs.CheckerboardEightWindowSum
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.free_orbit
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.free_score
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.active_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_local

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localCore),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localLaw),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.sum_localEuler),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.total_difference),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.shapeLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.free_orbit, ``PEPSProofs.ReadoutBorn.CheckerboardEight.orbit_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.free_score, ``PEPSProofs.ReadoutBorn.CheckerboardEight.free_orbit),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.free_score, ``PEPSProofs.ReadoutBorn.CheckerboardEight.score),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_sum, ``PEPSProofs.ReadoutBorn.CheckerboardEight.free_score),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_sum, ``PEPSProofs.ReadoutBorn.readoutEight_torusWord_eq_free_of_not_active),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_sum, ``PEPSProofs.ReadoutBorn.readoutEight_torusWord_valid),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.active_sum, ``PEPSProofs.ReadoutBorn.card_readoutEightActiveWindows_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_local, ``PEPSProofs.ReadoutBorn.CheckerboardEight.active_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_local, ``PEPSProofs.ReadoutBorn.CheckerboardEight.score_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_local, ``PEPSProofs.ReadoutBorn.CheckerboardEight.area_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.window_of_local, ``PEPSProofs.ReadoutBorn.CheckerboardEight.WindowBound)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8: the infinite family of tori from local colored windows."
