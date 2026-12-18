import PEPSProofs.CheckerboardSevenFanReadout
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.readBond_apply
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.readBond_pos
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.readBond_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.unpack_gram
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_entry
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bundle_trace
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_contract
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_energy
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.spin_haar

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_apply, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_pos, ``PEPSProofs.GaugeGrouping.exteriorGramTrace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_pos, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_apply),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_gram, ``Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.unpack_gram, ``PEPSProofs.ReadoutBorn.SevenBoundary.unpackLeg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.unpack_gram, ``Fintype.sum_prod_type),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.bundleAt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_entry, ``PEPSProofs.ReadoutBorn.SevenBoundary.unpackLeg),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bundle_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.bundleAt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bundle_trace, ``PEPSProofs.ReadoutBorn.SevenBoundary.live),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bundle_trace, ``Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_contract, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_contract, ``PEPSProofs.ReadoutBorn.SevenBoundary.bundleAt),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_contract, ``PEPSProofs.ReadoutBorn.SevenBoundary.atLabel),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_contract),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.unpack_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_energy, ``PEPSProofs.ReadoutBorn.SevenBoundary.energy_eq),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_haar, ``PEPSProofs.ReadoutBorn.SevenBoundary.spin_energy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_haar, ``PEPSProofs.ReadoutBorn.SevenBoundary.bundle_trace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_haar, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.haar_mixture),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_haar, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.inverse_convex),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.spin_haar, ``PEPSProofs.ReadoutBorn.SevenBoundary.readBond_pos)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for terminal contraction and independent donor comparison after Haar averaging"
