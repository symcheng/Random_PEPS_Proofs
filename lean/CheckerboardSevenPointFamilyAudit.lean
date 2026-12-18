import PEPSProofs.CheckerboardSevenPointFamily
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.family_norm
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.family_unit
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.family_cost_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rename_family
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rename_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.family_order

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_norm, ``PEPSProofs.ReadoutBorn.SevenBoundary.family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_norm, ``Fintype.prod_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_unit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_unit, ``MeasureTheory.measurePreserving_eval),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_cost_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_measurable),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_cost_measurable, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_pointMoment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rename_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rename_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.link),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rename_preserving, ``MeasureTheory.measurePreserving_piCongrLeft),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rename_preserving, ``MeasurableEquiv.piCongrLeft_apply_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.rename_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.rename_preserving),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.family_order, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_cost_measurable)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for a finite product of independent inputs and invariance under arbitrary edge order"
