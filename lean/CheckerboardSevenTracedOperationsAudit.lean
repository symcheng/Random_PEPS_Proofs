import PEPSProofs.CheckerboardSevenTracedOperations
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.drop_one
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.single_zero
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_single
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_native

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.drop_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.singleMoment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.drop_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.native_singleGift_lintegral),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.drop_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.gift_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.drop_one, ``PEPSProofs.ReadoutBorn.gaussianProbeTrace_rpow_lintegral_le_gamma),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.drop_one, ``PEPSProofs.ReadoutBorn.gaussianColumnMean_rpow_lintegral_eq_gamma),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.single_zero, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.singleMoment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.single_zero, ``PEPSProofs.ReadoutBorn.checkerboardSeven_gaussianSingleton_noGifts_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.single_zero, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_single, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.single_zero),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_single, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.drop_one),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_single, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.native_traced_twoGift_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_single),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.single_zero),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.traced_table),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeTrace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_native, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operation_price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeTrace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_native, ``PEPSProofs.ReadoutBorn.checkerboardSevenInverseEndpoint)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the 27 independent fully traced operations and their joint prices."
