import PEPSProofs.CheckerboardSevenSpliceCollect
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.gather_seam
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.gather_prior
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.start_zero
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.start_gather
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gather_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gather_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.seamList),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gather_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gather_prior, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gather_prior, ``PEPSProofs.ReadoutBorn.SevenBoundary.reversedBonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.gather_prior, ``PEPSProofs.ReadoutBorn.SevenBoundary.pack_right),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_disjoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.cross_prior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.plug),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_zero, ``PEPSProofs.ReadoutBorn.SevenBoundary.start),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.gather_prior),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.start_gather, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rev),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_disjoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.powers_collect, ``PEPSProofs.ReadoutBorn.SevenBoundary.powers)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for the closed register of a sender with all outgoing labels exposed"
