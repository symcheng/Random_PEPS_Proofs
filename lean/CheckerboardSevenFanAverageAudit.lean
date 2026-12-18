import PEPSProofs.CheckerboardSevenFanAverage
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_joint
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_spin_test
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rotor_last
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rotor_one
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rotor_bound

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_joint, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_joint, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_joint, ``PiLp.continuous_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_spin_test, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_joint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_spin_test, ``PEPSProofs.ReadoutBorn.SevenBoundary.continuous_spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_last, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_spin_test),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_last, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_haar),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_last, ``MeasureTheory.lintegral_lintegral_swap),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_one, ``PEPSProofs.ReadoutBorn.SevenBoundary.integrate_sum),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_one, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_norm),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_one, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_weight),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_one, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_slice),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_one, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_spin_test),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.split_all),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_one),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_bound, ``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_last)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for weighted splitting on all unmarked legs under a common Haar average"
