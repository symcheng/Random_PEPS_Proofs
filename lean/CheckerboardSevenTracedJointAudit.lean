import PEPSProofs.CheckerboardSevenTracedJoint
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_bound
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.joint_native_price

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.MixedGifts),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.narrowSevenRowDimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.smallRecipient98DimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.smallRecipientDimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.narrowSingleGiftDimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.singleGiftDimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.wideSingleGiftDimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonor14DimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonor98DimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonorWideDimerNative_inverse_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeMixed),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_of_gifts),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.joint_native_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.paired_of_gifts),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.joint_native_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_gifts),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.joint_native_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeMixed),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.joint_native_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeTrace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.joint_native_price, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.operationCharge)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the independent native Gaussian pair for each legal D=7 operation."
