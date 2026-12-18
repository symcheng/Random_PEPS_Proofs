import PEPSProofs.CheckerboardSevenRetainedWhite
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_block
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_trace
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_cost
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_size
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_one
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_two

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_block, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_trace, ``PEPSProofs.ReadoutBorn.coordinate_reindexSample),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_trace, ``PEPSProofs.gaussianColumnEnergy),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_block),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_trace, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rows_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_trace, ``PEPSProofs.gaussianColumnMean),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_cost, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_cost, ``PEPSProofs.ReadoutBorn.reindexSample_measurePreserving),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_cost, ``PEPSProofs.gaussianColumnEnergy_ae_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_cost, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_size, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.whiteBlock),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_size, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.rest),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.uniform_cost),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_size),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price, ``PEPSProofs.ReadoutBorn.checkerboardSeven_gaussianSingleton_noGifts_endpoint),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_sender),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_one, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.two_senders),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_price),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.incoming),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.white_two, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.price)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for product bounds for native white singletons feeding one black singleton"
