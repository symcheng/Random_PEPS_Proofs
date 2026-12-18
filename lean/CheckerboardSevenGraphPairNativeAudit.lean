import PEPSProofs.CheckerboardSevenGraphPairNative
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.array_empty
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.zero_array
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.one_array
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.two_array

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.arrayEnergy),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.whiteRows),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.array_empty, ``PEPSProofs.ReadoutBorn.SevenBoundary.dropUnit),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_array, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_empty),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_array, ``PEPSProofs.ReadoutBorn.readoutDimerDimensionMoment_eq_frobenius),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_array, ``PEPSProofs.ReadoutBorn.gaussianDimerFrobenius_ae_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_array, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.measurable_frobenius),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.zero_array, ``PEPSProofs.ReadoutBorn.readoutInverseEnergy_of_pos),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_array, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_average),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_array, ``PEPSProofs.ReadoutBorn.SevenBoundary.link_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.one_array, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.one_moment),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_array, ``PEPSProofs.ReadoutBorn.SevenBoundary.array_average),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_array, ``PEPSProofs.ReadoutBorn.SevenBoundary.twoLinks_gram),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_array, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_entry),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.two_array, ``PEPSProofs.ReadoutBorn.SevenGiftCertificate.Retained.pair_moment)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for reducing zero, one and two input dimer laws to the exact native moments"
