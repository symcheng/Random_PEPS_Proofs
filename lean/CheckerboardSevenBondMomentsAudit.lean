import PEPSProofs.CheckerboardSevenBondMoments
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitWords_sum
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pairCheck_sound
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_packed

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitWords_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitWords),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitWords_sum, ``PEPSProofs.ReadoutBorn.wickEightPackedOrbitCodes_data_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitWords_sum, ``PEPSProofs.ReadoutBorn.mem_wickEightOrbitCodes),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitWords_sum, ``PEPSProofs.ReadoutBorn.wickEightPermCode_injective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.orbitWords_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoment_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentPair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairCheck_sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairCheck),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairCheck_sound, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoments_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_triangle),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairCheck_sound),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinRowTest),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairCheck),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_packed, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the cached orbit traversal and reduction of SpinChecks to kernel tests."
