import PEPSProofs.CheckerboardSevenBondNumerators
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_empty
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorNumerator_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_eq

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freePairs_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_empty, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.free_empty_value),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_empty, ``Rat.cast_injective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_empty),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_eq, ``PEPSProofs.ReadoutBorn.wickEightSpinLength_le_seven),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeNumerator_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorNumerator_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq, ``Nat.cast_natAbs),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitMass),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator_eq)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Integer numerators in the paired-edge kernel and the orbit masses at dimension seven."
