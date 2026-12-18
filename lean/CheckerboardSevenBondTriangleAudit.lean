import PEPSProofs.CheckerboardSevenBondTriangle
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleSide_swap
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.childOrbit_pos
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.fromTriangle_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleMoment_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packedFactor_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_triangle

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleSide_swap, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleSide),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.childOrbit_pos, ``PEPSProofs.ReadoutBorn.wickEightSixOrbitSize_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.childOrbit_pos, ``PEPSProofs.ReadoutBorn.wickEightOrbit_self),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fromTriangle_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleSide_swap),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fromTriangle_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.massNumerator_balance),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fromTriangle_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.childOrbit_pos),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.fromTriangle_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fromTriangle),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleMoment_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.fromTriangle_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleMoment_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.momentPair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleMoment_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedFactor_eq, ``PEPSProofs.ReadoutBorn.wickEightPackedLengthLookup_code),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedFactor_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.factorNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedFactor_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedFactor),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.mem_spinColumns),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedFactor_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleMoment_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.rowNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_triangle, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleRow_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_triangle, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.SpinChecks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.spinChecks_of_triangle, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.triangleTest)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit the smaller-orbit triangle reduction of both spin moments."
