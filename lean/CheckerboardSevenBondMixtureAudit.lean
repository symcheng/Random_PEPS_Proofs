import PEPSProofs.CheckerboardSevenBondMixture
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonQ_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.lawQ_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.lawWeightQ_cast
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.mixtureQ_le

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.turnsQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.logTermBelow_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.polygonQ_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.stripPairQ_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawAt),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawWeightQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawWeightQ),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawWeightQ_cast, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawWeight),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixtureQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawQ_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixtureQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.lawWeightQ_cast),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixtureQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.law_weights),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.mixtureQ_le, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.localLaw)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for A lower bound for the weighted log sum with signed turns and exact coefficients."
