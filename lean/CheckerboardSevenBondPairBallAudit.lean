import PEPSProofs.CheckerboardSevenBondPairBall
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_pair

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost_bounds, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost_bounds, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.dimerBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_measurable),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge, ``PEPSProofs.ReadoutBorn.readoutCut_weighted_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge, ``PEPSProofs.ReadoutBorn.readoutCut_bound_of_all_exterior_weights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge, ``PEPSProofs.ReadoutBorn.deletionExteriorWeight_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_block),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.second_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharp_enlarge),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.outside_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost_bounds)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit no-gift dimer reductions outside the approximation ball."
