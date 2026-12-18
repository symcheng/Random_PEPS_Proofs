import PEPSProofs.CheckerboardSevenPointIdle
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.idle_rows
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.idle_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.idle_moment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.idle_cost
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.idle_average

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_rows, ``PEPSProofs.ReadoutBorn.SevenBoundary.physicalField),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_rows, ``Fintype.sum_of_injective),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.idle_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_inj),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.scale_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.idle_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_moment, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_count),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.idle_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_distinct),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.spread_card),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_average, ``PEPSProofs.ReadoutBorn.SevenBoundary.idle_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.idle_average, ``MeasureTheory.lintegral_congr_ae)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the inactive singleton cost for any almost surely normalized joint input"
