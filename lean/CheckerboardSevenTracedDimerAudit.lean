import PEPSProofs.CheckerboardSevenTracedDimer
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_native
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_native
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_target
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_target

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.angular_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_dimerSpectralAngle),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.oneRaw),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_six),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.angular_bound),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_twoDonorDimerSpectralAngle),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonorDimerSpectralAngle_pos_ae),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.twoRaw),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_six),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.singleGiftDimerNative_inverse_le_of_angle),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.upper),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.oneRaw),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_angle),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonorDimerNative_inverse_le_of_angle),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.upper),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.twoRaw),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_native, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_angle),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_target, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_native),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_target, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_target, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_native),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_target, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the native one- and two-gift traced dimer prices."
