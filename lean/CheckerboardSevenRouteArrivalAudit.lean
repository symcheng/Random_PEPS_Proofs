import PEPSProofs.CheckerboardSevenRouteArrival
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.peel_family
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.peel_integral
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.family_integrand
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.stocked_step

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.peel_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.peel_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.peel_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.peelLabel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.peel_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.peel_integral, ``MeasureTheory.lintegral_prod),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.peel_integral, ``MeasureTheory.measurePreserving_eval),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_integrand, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_integrand, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_integrand, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival, ``PEPSProofs.ReadoutBorn.SevenBoundary.peel_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_integrand),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival, ``PEPSProofs.ReadoutBorn.SevenBoundary.align_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrival_labels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival, ``PEPSProofs.ReadoutBorn.SevenBoundary.peel_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.stockedPair),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_arrival),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_step, ``PEPSProofs.ReadoutBorn.SevenBoundary.restPair)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Fresh independent link in both pending integrals"
