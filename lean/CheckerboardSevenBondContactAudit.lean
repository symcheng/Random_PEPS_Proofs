import PEPSProofs.CheckerboardSevenBondContact
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_order
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_gamma
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.single_shape
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.single_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_factor
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.single_trace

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_order, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_order, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_order, ``PEPSProofs.ReadoutBorn.checkerboardSevenInverseEndpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_gamma, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_gamma, ``PEPSProofs.ReadoutBorn.checkerboardSeven_gaussianSingleton_noGifts_endpoint),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_gamma, ``PEPSProofs.ReadoutBorn.gaussianColumnMean_rpow_lintegral_eq_gamma),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_shape, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleBlock),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_shape, ``PEPSProofs.ReadoutBorn.bornClosedSiteShape),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_shape, ``PEPSProofs.ReadoutBorn.bornSiteProfile),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_shape),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_gamma),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.singleCost_order),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_factor, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_factor, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_factor, ``PEPSProofs.ReadoutBorn.CheckerboardDirect.factor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_factor, ``PEPSProofs.ReadoutBorn.contraction_sharp_eq_bornDefect),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sharpPower_factor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut, ``PEPSProofs.ReadoutBorn.readoutEight_earlierLegs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut, ``PEPSProofs.ReadoutBorn.CheckerboardPlan.degree_contacts),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut, ``PEPSProofs.ReadoutBorn.readoutCut_bound_of_all_exterior_weights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut, ``PEPSProofs.ReadoutBorn.gaussianGraph_weightedFresh_lintegral_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_trace, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_cut),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.single_trace, ``PEPSProofs.ReadoutBorn.history)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the six no-gift singleton moments on the original Gaussian vertices."
