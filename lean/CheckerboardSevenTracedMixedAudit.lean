import PEPSProofs.CheckerboardSevenTracedMixed
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_zero
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_of_gifts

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeMixed),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.singleMoment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single, ``PEPSProofs.ReadoutBorn.checkerboardSeven_gaussianSingleton_noGifts_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.native_singleGift_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.native_twoGift_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_zero, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeMixed),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_zero, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_zero, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.all_gaussianDimer_noGifts_endpoints),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_zero),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.MixedGifts),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_of_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_native),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_of_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_of_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeMixed),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_of_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeTrace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_of_gifts, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operationCharge)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for pairing the native laws under the same legal block label."
