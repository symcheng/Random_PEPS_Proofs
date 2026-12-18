import PEPSProofs.CheckerboardEightTorus
import Lean

#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.extra_bounds
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.seam
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.opposite
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.degree_le
#print axioms PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields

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
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.extra_bounds, ``Real.log_two_gt_d9),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.seam, ``PEPSProofs.ReadoutBorn.CheckerboardEight.extra_bounds),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.seam, ``Real.rpow_le_rpow_of_exponent_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.opposite, ``PEPSProofs.ReadoutBorn.checkerboardSevenBlack_adj),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.degree_le, ``PEPSProofs.torus_degree_four),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardEight.field_sum),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardEight.degree_le),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardEight.opposite),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``PEPSProofs.ReadoutBorn.CheckerboardEight.seam),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``PEPSProofs.ReadoutBorn.torus_rootedDeletionPeeling),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``PEPSProofs.ReadoutBorn.twice_wickLostInteriorEdges_add_boundary),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``TNLean.PEPS.card_incidentEdge),
    (``PEPSProofs.ReadoutBorn.CheckerboardEight.torus_fields, ``PEPSProofs.torus_degree_four)]
  for (src, dst) in edges do
    let d ← getConstInfo src
    unless d.getUsedConstantsAsSet.contains dst do
      throwError m!"Missing use of {dst} in {src}"
  logInfo m!"Checked {edges.length} direct dependencies for D = 8 torus alternation, lift and seam cost"
