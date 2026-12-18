import PEPSProofs.CheckerboardSevenBondTransform
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_submasks
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packedKernel_eq
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoment_eq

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_submasks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.submasks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_submasks, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.maskAt_bijective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorTerms),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sum_submasks),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeAt_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedKernel_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedKernel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedKernel_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.maskAt_bijective),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedKernel_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorAt_eq),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedKernel_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelNumerator),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoment_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoment),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedMoment_eq, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.packedKernel_eq)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Audit signed mask sums and the packed kernel before both moment powers."
