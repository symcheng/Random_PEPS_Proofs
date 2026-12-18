import PEPSProofs.CheckerboardSevenFanTransfer
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_weighted
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_invariant
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.insert_haar
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.weighted_transfer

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_weighted, ``PEPSProofs.ReadoutBorn.SevenBoundary.continuous_spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_weighted, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_invariant, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_weighted),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_invariant, ``MeasureTheory.MeasurePreserving.lintegral_comp),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.insert_haar, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_invariant),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.insert_haar, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_weighted),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.insert_haar, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_spin_test),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.insert_haar, ``MeasureTheory.lintegral_lintegral_swap),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.weighted_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.insert_haar),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.weighted_transfer, ``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_cost),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.weighted_transfer, ``MeasureTheory.lintegral_mul_const)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for retained rotation with arbitrary invariant scalar weights and fresh samples"
