import PEPSProofs.CheckerboardSevenPointCount
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.empty_family
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.one_family
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.two_family
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.count_family
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.active_family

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.zero_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.empty_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.one_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_family, ``MeasureTheory.measurePreserving_eval),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.two_point),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.moment_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_family, ``MeasureTheory.measurePreserving_piFinTwo),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_twoLinks),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.family_order),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.empty_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.one_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.count_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.two_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.active_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.count_family),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.active_family, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the actual block cost averaged over any zero, one or two incoming edges"
