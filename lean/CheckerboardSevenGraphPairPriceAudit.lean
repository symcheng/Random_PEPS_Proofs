import PEPSProofs.CheckerboardSevenGraphPairPrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_capacity
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.dimer_rows
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_mixed_rows
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.pair_trace_rows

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_capacity, ``PEPSProofs.ReadoutBorn.CheckerboardSevenBlock.capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_capacity, ``PEPSProofs.ReadoutBorn.SevenDimerCertificate.dimerBlock),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_rows, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_le_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.one_mono),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.two_mono),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_mixed_rows, ``PEPSProofs.ReadoutBorn.SevenBoundary.rows_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_mixed_rows, ``PEPSProofs.ReadoutBorn.SevenBoundary.dimer_rows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_mixed_rows, ``PEPSProofs.ReadoutBorn.SevenBoundary.pair_capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_mixed_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeMixed),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_trace_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeTrace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.pair_trace_rows, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.dimerMoment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for one or two physical rows at the actual black vertex"
