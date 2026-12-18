import PEPSProofs.CheckerboardSevenTracedTable
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.zero_rows
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows
#print axioms PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.traced_table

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
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.zero_rows, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_mono),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.zero_rows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.small_trace),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.zero_rows, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.Prices),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.zero_rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_mono),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_target),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_mono),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_target),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.traced_table, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.all_rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.traced_table, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.Prices),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.traced_table, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.dimerBlock),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.traced_table, ``PEPSProofs.ReadoutBorn.CheckerboardSevenBlock.rows),
    (``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.traced_table, ``PEPSProofs.ReadoutBorn.CheckerboardSevenBlock.columns)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the fully traced dimer table for all row and column slots."
