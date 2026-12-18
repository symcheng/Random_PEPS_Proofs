import PEPSProofs.CheckerboardSevenBondPacked
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packedDelete_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packedRestrict_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.maskAt_bijective
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedDelete_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedDelete),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedDelete_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.deleteSlot),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedDelete_eq, ``PEPSProofs.ReadoutBorn.wickEightPack_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedDelete_eq, ``PEPSProofs.ReadoutBorn.wickEightPackedDigit_code),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedRestrict_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedRestrict),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedRestrict_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.restrictSpin),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedRestrict_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedDelete_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.maskAt_bijective, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.maskAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packEnd),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_restrict),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedRestrict_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq, ``PEPSProofs.ReadoutBorn.wickEightPackedInverse_code),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq, ``PEPSProofs.ReadoutBorn.wickEightPackedLengthLookup_code),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq, ``PEPSProofs.ReadoutBorn.wickEightPackedDistanceLookupFromInverse_code)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the base-eight free numerator evaluator and complete mask numbering."
