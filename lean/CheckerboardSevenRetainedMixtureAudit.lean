import PEPSProofs.CheckerboardSevenRetainedMixture
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_output
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pure
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.spectral_weights
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_spectral
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_convex
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_jensen
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_projector
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_mixture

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_output, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_partial),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_output, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pure, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pure, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.projector),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pure, ``QICLean.HaarProjection.ofLp_starAction),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pure, ``Matrix.star_mulVec),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pos, ``Matrix.PosSemidef.partialTraceLeft),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.spectral_weights, ``Matrix.IsHermitian.trace_eq_sum_eigenvalues),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_spectral, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_spectral, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.projector),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_spectral, ``Matrix.PosSemidef.eq_sum_eigenvalue_smul_eigenprojector),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_convex, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_convex, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_finset_jensen),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_jensen, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.spectral_weights),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_jensen, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_jensen, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_spectral),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_jensen, ``Matrix.PosSemidef.eigenvalues_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_projector, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_pure),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_projector, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_pure),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_mixture, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_jensen),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_mixture, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.spectral_weights),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_mixture, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.continuous_output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_mixture, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_projector)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for mixed retained states and the independent donor inequality"
