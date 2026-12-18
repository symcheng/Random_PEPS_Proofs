import PEPSProofs.CheckerboardSevenRetainedFactor
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_mul
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_energy
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_scale
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_radius
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_sample),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_marginal),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_mul, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_mul, ``ENNReal.mul_inv),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_mul, ``ENNReal.mul_rpow_of_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_energy, ``LinearMap.continuous_of_finiteDimensional),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_scale, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_scale, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_scale, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_mul),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_scale, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_radius, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_convex),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.weight),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.gaussian_block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_radius),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_scale),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.factor_inverse, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_dataGram)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for separation of the scalar cost for real inverse moments"
