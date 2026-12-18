import PEPSProofs.CheckerboardSevenRetainedWeight
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_scale
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.scale
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.weight
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.normalized_state
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_weighted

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_scale, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_scale, ``Matrix.smul_mul),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.scale, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.scale, ``Finset.smul_sum),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.weight, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.weight, ``Finset.mul_sum),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.normalized_state, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.traceNormalized),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.normalized_state, ``Matrix.PosSemidef.trace_eq_zero_iff),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.normalized_state, ``Matrix.PosSemidef.trace_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_weighted, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.normalized_state),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_weighted, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_mixture),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_weighted, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.ConvexTest.scale),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_weighted, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.output_scale),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_weighted, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donorDensity)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the trace weight and the zero block"
