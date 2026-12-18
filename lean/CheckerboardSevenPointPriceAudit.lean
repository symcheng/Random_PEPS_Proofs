import PEPSProofs.CheckerboardSevenPointPrice
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_tariffs
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_capacity
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.point_le
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_tariffs, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tracedTarget),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_tariffs, ``PEPSProofs.ReadoutBorn.checkerboardSevenInverseEndpoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_capacity, ``PEPSProofs.ReadoutBorn.CheckerboardSevenBlock.capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_le, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_capacity),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.point_le, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_tariffs),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.native_bound),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.nativeTrace),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.TracedDimer.mixed_single),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price, ``PEPSProofs.ReadoutBorn.SevenBoundary.traced_point_price),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price, ``PEPSProofs.ReadoutBorn.SevenBoundary.point_le),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mixed_point_price, ``PEPSProofs.ReadoutBorn.SevenBoundary.rowCount)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the singleton tariff in both sharp and traced branches, with or without an observation"
