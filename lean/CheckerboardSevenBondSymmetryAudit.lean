import PEPSProofs.CheckerboardSevenBondSymmetry
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_relabel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.cross_relabel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring_relabel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_relabel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue_relabel
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue_relabel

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_relabel, ``PEPSProofs.ReadoutBorn.finProdFinEquiv_pair),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_relabel, ``PEPSProofs.ReadoutBorn.wickEightPairRelabel_apply),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_index),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.pairOf_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.cross_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.wiring_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.loops),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_relabel, ``Equiv.Perm.cycleType_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_relabel, ``Equiv.Perm.card_support_conj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.freeValue_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue_relabel, ``Finset.sum_equiv),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue_relabel, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.sectorValue_relabel),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.kernelValue_relabel, ``Fintype.sum_equiv)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for Simultaneous relabeling on both banks of the marked edge kernel."
