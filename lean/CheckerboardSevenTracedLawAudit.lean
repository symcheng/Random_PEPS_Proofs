import PEPSProofs.CheckerboardSevenTracedLaw
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.gift_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_measurable
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_psd
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_mono
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_mono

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_eq, ``PEPSProofs.ReadoutBorn.normalizedGaussianWishart),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_eq, ``PEPSProofs.ReadoutBorn.gaussianWishartRadial),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos, ``PEPSProofs.gaussianProbeTrace_ae_pos_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos, ``PEPSProofs.ReadoutBorn.normalizedGaussianWishart_posSemidef),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos, ``PEPSProofs.ReadoutBorn.normalizedGaussianWishart_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos, ``PEPSProofs.ReadoutBorn.gaussianProbeMatrix_trace_re_ae_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.gift_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.single),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.gift_trace, ``PEPSProofs.ReadoutBorn.normalizedGaussianWishart_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_measurable, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_measurable, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_dimerNormalized_entry),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_psd, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_psd, ``PEPSProofs.ReadoutBorn.normalizedGaussianWishart_posSemidef),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.gift_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.singleGiftDimerNative_reduce_lintegral),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.gift_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.twoDonorDimerNative_reduce_lintegral),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_measurable),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_psd),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_mono),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_mono),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_measurable),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.pair_psd)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for row monotonicity for both original Gaussian laws."
