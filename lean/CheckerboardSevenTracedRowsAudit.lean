import PEPSProofs.CheckerboardSevenTracedRows
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow_preserving
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.matrix_leave
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_nonneg
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_mean
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_mean
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_mono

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow_preserving, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow_preserving, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.restrictGaussian_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow_preserving, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.matrix_leave, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.matrix_leave, ``PEPSProofs.ReadoutBorn.dimer_leaveOne_mean),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.matrix_leave, ``PEPSProofs.gaussianProbeMatrix_apply),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.measurable_probeTrace_joint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_nonneg, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_nonneg, ``PEPSProofs.gaussianProbeMatrix_posSemidef),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_mean, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_mean, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.matrix_leave),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_mean, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_mean, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.matrix_leave),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow_preserving),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_mean),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.dimer_lintegral_uniform_marginal),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_finset_jensen),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ, ``PEPSProofs.ReadoutBorn.dimerUniformWeight_sum),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.deleteRow_preserving),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.measurable_energy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.energy_nonneg),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_mean),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.dimer_lintegral_uniform_marginal),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_finset_jensen),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ, ``PEPSProofs.ReadoutBorn.dimerUniformWeight_sum),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.black_succ),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.white_succ),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment_mono, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for monotonicity under adding rows to either endpoint."
