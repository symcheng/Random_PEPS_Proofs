import PEPSProofs.CheckerboardSevenFanTariff
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.white_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bare_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.one_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.two_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.zero_step
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_pending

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.send_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_step, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.white_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.nextMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.send_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step, ``MeasureTheory.lintegral_mul_const),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.nextMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.bare_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bare_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.bare_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.one_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_fed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_linkMatrix),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.two_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_fed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_twoLinks),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_step, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_wide_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_partner),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_step),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.next_weighted),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.ensemble_pending, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for white and dimer senders on the graph with retained pending inputs"
