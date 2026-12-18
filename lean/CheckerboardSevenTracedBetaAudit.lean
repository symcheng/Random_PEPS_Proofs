import PEPSProofs.CheckerboardSevenTracedBeta
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.beta_six
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.conditional_six
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_psd
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_six
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_six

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.beta_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.integerInverseRadial_eq_cast),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.conditional_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.beta_six),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.conditional_six, ``PEPSProofs.ReadoutBorn.checkerboardSeven_fixedDensity_angular_inverse_le),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_psd, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.oneDensity),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.oneDensity),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_psd),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_psd),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.conditional_six),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_dimerSpectralAngle),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.conditional_six),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonorDimerSpectralDensity_posSemidef),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonorDimerSpectralDensity_trace_one_ae),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_six, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_twoDonorDimerSpectralAngle)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for both traced dimer beta bounds."
