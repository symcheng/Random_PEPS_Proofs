import PEPSProofs.CheckerboardSevenRetainedProbe
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_probe
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_eval
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos, ``PEPSProofs.gaussianProbeMatrix_posSemidef),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe_pos, ``Matrix.PosSemidef.trace_mul_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donorDensity),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donorMatrix),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos, ``Matrix.posSemidef_self_mul_conjTranspose),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.donor_opposite_gram_eq_wishart),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.oppositeDonorSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace, ``PEPSProofs.ReadoutBorn.gaussianProbeMatrix_trace_re_ae_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace, ``PEPSProofs.ReadoutBorn.normalizedGaussianWishart_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_probeTrace_joint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq, ``PEPSProofs.gaussianProbeTrace_ae_pos_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq, ``PEPSProofs.ReadoutBorn.measurable_readoutInverseEnergy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.native_singleGift_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_donor),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_trace, ``Matrix.trace_kronecker),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_eval, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_eval, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.probe),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_probe_eq),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_eval),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.donor_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_probe, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.native_twoGift_endpoint)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for native singleton probes with the extended inverse"
