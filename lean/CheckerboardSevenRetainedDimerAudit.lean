import PEPSProofs.CheckerboardSevenRetainedDimer
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_block
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_entry
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_frobenius
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_price
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_one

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.partner),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_entry, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_entry, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.partner),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_entry, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.columns),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_entry, ``PEPSProofs.ReadoutBorn.coordinate_reindexSample),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_entry),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_trace, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_frobenius, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_frobenius, ``QICLean.ComplexGaussian.coordinate_apply),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_frobenius),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius_ae_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_cost),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_price, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.all_gaussianDimer_noGifts_endpoints),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.dimer_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.price)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the dimer-to-singleton Gaussian bound including both scalar charges"
