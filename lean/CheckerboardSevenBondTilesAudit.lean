import PEPSProofs.CheckerboardSevenBondTiles
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_offsets
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_point
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.face_sites
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_used
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_center
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.covered_iff
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.along_halo
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.along_le_degree
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_tile
#print axioms PEPSProofs.ReadoutBorn.CheckerboardSeven.core_sum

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
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_offsets, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_offsets, ``PEPSProofs.ReadoutBorn.CheckerboardNine.cornerOffset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_offsets, ``PEPSProofs.ReadoutBorn.readoutEightWindowPosition),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_point, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_offsets),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_point, ``PEPSProofs.ReadoutBorn.readoutEightTorusWindowVertex),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.face_sites, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceSites),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.face_sites, ``PEPSProofs.ReadoutBorn.CheckerboardNine.cornerOffset),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_used, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_point),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_used, ``PEPSProofs.ReadoutBorn.checkerboardSevenSelectedFaces),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_used, ``PEPSProofs.ReadoutBorn.readoutEight_torusColor_eq_one_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_center, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_point),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_center, ``PEPSProofs.ReadoutBorn.readoutEight_torusWindowVertex_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.covered_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_used),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.covered_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.face_sites),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.covered_iff, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_center),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.covered_iff, ``PEPSProofs.ReadoutBorn.checkerboardSevenFaceHalo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_halo, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_used),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_halo, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.tile_point),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_halo, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.face_sites),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_le_degree, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_halo),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_le_degree, ``PEPSProofs.ReadoutBorn.readoutEight_torusWindowVertex_contains_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_le_degree, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_tile, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.along),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.blank_tile, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.covered),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.core_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.covered_iff),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.core_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.along_le_degree),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.core_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreLog),
    (``PEPSProofs.ReadoutBorn.CheckerboardSeven.core_sum, ``PEPSProofs.ReadoutBorn.CheckerboardSeven.coreAt)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for lower-left anchors, the seven-dimensional halo and its side-degree bound"
