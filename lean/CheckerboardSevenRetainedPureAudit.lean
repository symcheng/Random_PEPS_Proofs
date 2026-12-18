import PEPSProofs.CheckerboardSevenRetainedPure
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_unit
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_smul
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_sample
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_partial
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_marginal
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_unit, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_unit, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.projector),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_unit, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.traceNormalized),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_smul, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_smul, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.projector),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_smul, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.traceNormalized),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_sample, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_smul),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_sample, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donorDensity),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_sample, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donorMatrix),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_sample, ``QICLean.HaarProjection.coordinate_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_partial, ``continuous_matrix),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_marginal, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_partial),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_marginal, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.projector),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_marginal),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_unit),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_smul),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.marginal_sample),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure, ``PEPSProofs.ReadoutBorn.readoutHaar_angular_lintegral),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure, ``QICLean.HaarProjection.law_map_sampleEquiv)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Haar law of a retained virtual marginal"
