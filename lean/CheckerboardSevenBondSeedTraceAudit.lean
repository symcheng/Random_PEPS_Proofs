import PEPSProofs.CheckerboardSevenBondSeedTrace
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seedTariff_finite
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_tariff_bound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_ratio_noise
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_trace_moment
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seedBudget_finite
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seedLog_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_square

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedTariff_finite, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedTariff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedTariff_finite, ``PEPSProofs.ReadoutBorn.readoutEightStartupDimerMoment_finite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedTariff_finite, ``PEPSProofs.ReadoutBorn.readoutEightStartupSingletonMoment_finite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_tariff_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedTariff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_tariff_bound, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.tally_sites),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_tariff_bound, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.tariff_balance),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_ratio_noise, ``PEPSProofs.ReadoutBorn.deletionForwardRatio),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_ratio_noise, ``PEPSProofs.ReadoutBorn.contraction_empty_history),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_trace_moment, ``PEPSProofs.ReadoutBorn.ReadoutEightPlaquette.seed),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_trace_moment, ``PEPSProofs.ReadoutBorn.ReadoutEightCoreOrder.moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_trace_moment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_tariff_bound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_trace_moment, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.trace_ratio_noise),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_trace_moment, ``PEPSProofs.ReadoutBorn.ReadoutCutRatioMoment.mono_cost),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedBudget_finite, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedBudget),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedBudget_finite, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedTariff_finite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedLog_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedLog_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedBudget_finite),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_square, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.CutPair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_square, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seedLog_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_square, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_ball_moment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_square, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.seed_trace_moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the traced two-site seed, both startup singletons and the common finite seed price."
