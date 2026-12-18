import PEPSProofs.CheckerboardSevenSpliceEdges
import Lean

#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bonds_disjoint
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rim
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.middle_union
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.middle_card
#print axioms PEPSProofs.ReadoutBorn.SevenBoundary.internal_count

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
    (``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_disjoint, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_disjoint, ``Finset.disjoint_left),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rim, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_rim, ``TNLean.PEPS.IsRegionBoundaryEdge),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam, ``PEPSProofs.ReadoutBorn.SevenBoundary.Cross),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.middle_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.middle),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.middle_union, ``PEPSProofs.ReadoutBorn.SevenBoundary.mem_bonds),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.middle_card, ``PEPSProofs.ReadoutBorn.SevenBoundary.middle_union),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.middle_card, ``PEPSProofs.ReadoutBorn.SevenBoundary.bonds_seam),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.middle_card, ``Finset.card_union_of_disjoint),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.internal_count, ``PEPSProofs.ReadoutBorn.SevenBoundary.edgesIn),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.internal_count, ``PEPSProofs.ReadoutBorn.SevenBoundary.middle),
    (``PEPSProofs.ReadoutBorn.SevenBoundary.internal_count, ``Fintype.card_congr)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for normalization counts of the two regions and their common bonds"
