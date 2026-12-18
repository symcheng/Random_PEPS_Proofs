import PEPSProofs.CheckerboardSevenTracedEnvelope
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.inverse_tangent
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.cubic_residual
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.envelope
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.polynomial_mean
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.angular_bound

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.envelope, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.coeff),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.envelope, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.inverse_tangent),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.envelope, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.cubic_residual),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.polynomial_mean, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.coeff),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.angular_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.polynomial_mean),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.angular_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.envelope),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.angular_bound, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.upper)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the degree-six bound on the traced dimer angles."
