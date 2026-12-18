import PEPSProofs.CheckerboardSevenFanCost
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.measurable_delivery
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.positive_integral
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.delivered_ne
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.energy_smul
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rotor_smul
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.rotor_cost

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_delivery, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_delivery, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_delivery, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.positive_integral, ``MeasureTheory.lintegral_pos_iff_support),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_ne, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_delivery),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_ne, ``PEPSProofs.ReadoutBorn.SevenBoundary.positive_integral),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.delivered_ne, ``ENNReal.rpow_pos_of_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.energy_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.energy_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.vector),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_smul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_smul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_smul, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_spin_test),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_smul, ``PEPSProofs.ReadoutBorn.SevenBoundary.measurable_inverse),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_cost, ``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_smul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_cost, ``ENNReal.top_mul),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.rotor_cost, ``ENNReal.top_rpow_of_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the sending cost includes the entire squared radius including the zero case"
