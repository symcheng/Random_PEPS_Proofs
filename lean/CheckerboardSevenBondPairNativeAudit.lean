import PEPSProofs.CheckerboardSevenBondPairNative
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_price
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_dimensions
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.closed_count
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.mixed_dimer
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_of_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_minimal
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_dimer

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPairCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_price, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.all_gaussianDimer_noGifts_endpoints),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_price, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_price),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_dimensions, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_mono),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_dimensions, ``PEPSProofs.ReadoutBorn.CheckerboardNine.mark),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closed_count, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.earlierBoundary_card_at),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.closed_count, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.degree_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.closed_count),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut, ``PEPSProofs.ReadoutBorn.CheckerboardNine.native_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut, ``PEPSProofs.ReadoutBorn.ReadoutGraphDimer.earlierBoundary_closed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_dimensions),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixed_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ball_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixed_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_minimal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SmallTrace),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_minimal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_minimal, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_of_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixed_dimer),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_minimal),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.plain_dimer, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePairCost_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.native_pair_cut),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair_bound, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment.mono_cost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.active_pair_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_of_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.ballPiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_of_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracePiece),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_of_empty, ``PEPSProofs.ReadoutBorn.history)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for sharp no-gift dimers against all nine mixed targets and the traced scalar."
