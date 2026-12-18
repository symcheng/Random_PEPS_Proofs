import PEPSProofs.CheckerboardSevenRouteFamily
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.split_family
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.align_moment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.split_integral
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.stocked_integral
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.rename_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.splitLabels),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.attach),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.align_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.net_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.align_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.rename_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_integral, ``MeasureTheory.measurePreserving_sumPiEquivProdPi_symm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.split_integral, ``MeasureTheory.lintegral_prod_symm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_integral, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.align_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.kernel_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked_split, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked, ``PEPSProofs.ReadoutBorn.SevenBoundary.pendingMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked, ``PEPSProofs.ReadoutBorn.SevenBoundary.registered),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.stocked, ``PEPSProofs.ReadoutBorn.SevenBoundary.family)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Splitting independent pending inputs with their labels and inverse moments"
